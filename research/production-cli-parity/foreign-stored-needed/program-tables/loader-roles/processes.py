"""Cross the actual Linux AT_PHDR program and glibc dlopen/dlinfo on one DSO."""
import argparse
from pathlib import Path
import json
import struct
import subprocess
import resource

from replay import HERE, ROW, SENTINEL, heap, alternate, ph, sections, run, digest, descriptor

def explicit(src,dst,election,kind):
    b=bytearray(src.read_bytes())
    phoff,n=ph(b)
    rows=[ROW.unpack_from(b,phoff+i*ROW.size) for i in range(n)]
    alt=sections(b)[b".alternative"]
    off,va=alt[4],alt[3]
    unused=[i for i,row in enumerate(rows) if row[0] in (4,0x6474e550)]
    declarations=[(6,4,phoff,0 if target==0 else va,0 if target==0 else va,n*ROW.size,n*ROW.size,8)
                  for target in election]
    keep=[row for i,row in enumerate(rows) if i not in unused[:len(election)]]
    canonical=declarations+keep
    for i,row in enumerate(canonical): ROW.pack_into(b,phoff+i*ROW.size,*row)
    b[off:off+n*ROW.size]=b[phoff:phoff+n*ROW.size]
    name=b"NixOS\0" if kind==0x63a86cb6 else b"VEND\0"
    desc=descriptor(kind)
    note=struct.pack("<III",len(name),len(desc),kind)+name
    note+=bytes(-len(note)%4)+desc
    ROW.pack_into(b,off,4,4,off+1024,va+1024,va+1024,len(note),len(note),4)
    b[off+1024:off+1024+len(note)]=note
    dst.write_bytes(b); dst.chmod(0o755)

def actual(exe,path):
    result=run(exe+[path])
    return {"exit":result.returncode,"bytes":result.stdout.hex()}

def main(args):
    d=args.work.resolve()
    d.mkdir(exist_ok=False)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    helper=d/"reader"
    subprocess.run(["cc","-DOPEN_OBJECT","-o",helper,HERE/"observe.c","-ldl"],check=True)
    seed=d/"base.so"
    subprocess.run(["cc","-fPIC","-nostdlib","-ffreestanding","-fno-stack-protector","-shared",
                    "-Wl,-e,_start,-rpath,/original-search-path","-o",seed,HERE/"observe.c",HERE/"owner.c"],check=True)
    odd=d/"heap.so"
    heap(seed,odd)
    seeds={"canonical":seed,"heap":odd}
    variants=[("vendor",0x67123456,b"VEND\0","complete"),
              ("cache",0x63a86cb6,b"NixOS\0","complete"),
              ("short-frame",0x63a86cb6,b"NixOS\0","bad-frame"),
              ("bad-descriptor",0x63a86cb6,b"NixOS\0","bad-descriptor")]
    for label,kind,name,mode in variants:
        dst=d/f"heap-{label}.so"
        alternate(odd,dst,kind,name,mode)
        seeds[dst.stem]=dst
    for label,order in [("last-zero",[1,0]),("last-alt",[0,1]),("unique-alt",[1])]:
        for kind in (0x67123456,0x63a86cb6):
            dst=d/f"{label}-{kind:x}.so"
            explicit(seed,dst,order,kind)
            seeds[dst.stem]=dst
    obs=lambda file: {"exec":actual([],file),"open":actual([helper],file)}
    results={}
    for label,src in seeds.items():
        before=src.read_bytes()
        observed=obs(src)
        routes={}
        for route in ["flag","legacy"]:
            out=d/f"{label}-{route}.out"
            out.write_bytes(SENTINEL); out.chmod(0o755)
            cmd=([args.cli,"--set-rpath","/trial","--output",out,src] if route=="flag"
                 else [args.cli,"set-rpath","--output",out,"/trial",src])
            status=run(cmd)
            details={"exit":status.returncode,"stderr":status.stderr.decode(errors="replace").strip()}
            if status.returncode==0:
                after=obs(out)
                details.update(sha256=digest(out.read_bytes()),observation=after,raw_same=after==observed,
                               path=run([args.cli,"--print-rpath",out]).stdout.decode().strip())
            else: assert out.read_bytes()==SENTINEL,label
            assert src.read_bytes()==before,label
            routes[route]=details
        results[label]={"source":digest(before),"before":observed,"routes":routes}
    print(json.dumps({"binary":digest(args.cli.read_bytes()),"cases":results},sort_keys=True,indent=2))
if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--cli",type=Path,required=True); a.add_argument("--work",type=Path,required=True)
    main(a.parse_args())
