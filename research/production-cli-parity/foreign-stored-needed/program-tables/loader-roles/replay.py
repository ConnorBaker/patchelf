"""Run on native Linux/AArch64. Supply an empty/new private output directory."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROW = struct.Struct("<IIQQQQQQ")
SENTINEL = b"untouched\n"

def run(args):
    return subprocess.run(list(map(str,args)), capture_output=True, timeout=20)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def ph(b):
    off, = struct.unpack_from("<Q",b,32)
    size,count = struct.unpack_from("<HH",b,54)
    assert size == ROW.size
    return off,count

def sections(b):
    pos, = struct.unpack_from("<Q",b,40)
    step,num,names=struct.unpack_from("<HHH",b,58)
    headers=[struct.unpack_from("<IIQQQQIIQQ",b,pos+i*step) for i in range(num)]
    names_offset=headers[names][4]
    return {bytes(b[names_offset+r[0]:].split(b"\0",1)[0]):r for r in headers}

def heap(src,dst):
    b=bytearray(src.read_bytes())
    old,n=ph(b)
    new=((len(b)//65536)+2)*65536
    rows=b[old:old+ROW.size*n]
    struct.pack_into("<Q",b,32,new)
    b+=bytes(new-len(b))+rows
    dst.write_bytes(b)
    dst.chmod(0o755)

def descriptor(kind):
    return (b"ld-linux-aarch64.so.1\0=/lib/ld-linux-aarch64.so.1\0\0"
            if kind == 0x63a86cb6 else b"A\0A\0\0")

def alternate(src,dst,kind,owner,mode):
    b=bytearray(src.read_bytes())
    sec=sections(b)[b".alternative"]
    # This heap fixture leaves the original file PHT intact but unused by glibc.
    # Kernel linked address zero instead reads rows starting at the ELF header.
    # Rows 2 and 3 therefore change only the otherwise dormant first table.
    desc=descriptor(kind)
    note=struct.pack("<III",len(owner),len(desc),kind)+owner
    note+=bytes(-len(note)%4)+desc
    if mode=="bad-frame":
        note=struct.pack("<I",0xfffffff0)+note[4:]
    if mode=="bad-descriptor":
        note=note[:-1]+b"!"
    at=sec[4]+1024
    va=sec[3]+1024
    ROW.pack_into(b,2*ROW.size,1,4,0,0,0,va+128,va+128,65536)
    ROW.pack_into(b,3*ROW.size,4,4,at,va,va,len(note),len(note),4)
    b[at:at+len(note)]=note
    dst.write_bytes(b)
    dst.chmod(0o755)

def opened(helper,path):
    p=run([helper,path])
    if p.returncode: return {"exit":p.returncode,"error":p.stderr.decode(errors="replace")}
    offset,count=map(int,p.stdout.split())
    return {"exit":0,"count":count,
            "table":"outside mapped file" if offset>len(path.read_bytes()) else offset}

def exec_main(path):
    p=run([path])
    return {"exit":p.returncode,"at_phdr_16":p.stdout.hex()}

def main(args):
    d=args.work.resolve()
    d.mkdir(exist_ok=False)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    helper=d/"dlinfo"
    subprocess.run(["cc","-o",helper,HERE/"native.c","-ldl"],check=True)
    seeds={}
    for label,extra in [("no-slot",[]),("slot",["-Wl,-rpath,/original-search-path"])]:
        for typ,flags,source in [
            ("provider",["-shared","-fPIC"],"owner.c"),
            ("dual",["-nostdlib","-shared","-fPIC","-Wl,-e,_start"],"aux.S"),
        ]:
            base=d/f"{typ}-{label}.so"
            subprocess.run(["cc",*flags,*extra,"-o",base,HERE/source],check=True)
            candidate=d/f"{typ}-{label}-heap.so"
            heap(base,candidate)
            seeds[base.stem]=base
            seeds[candidate.stem]=candidate
            if typ=="provider":
                for variant,kind,owner,mode in [
                    ("vendor",0x67123456,b"VEND\0","complete"),
                    ("cache",0x63a86cb6,b"NixOS\0","complete"),
                    ("bad-frame",0x63a86cb6,b"NixOS\0","bad-frame"),
                    ("bad-descriptor",0x63a86cb6,b"NixOS\0","bad-descriptor"),
                ]:
                    ds=d/f"{label}-{variant}.so"
                    alternate(candidate,ds,kind,owner,mode)
                    seeds[ds.stem]=ds
    evidence={}
    for tag,src in seeds.items():
        raw=src.read_bytes()
        result={"source_sha256":digest(raw),"source_open":opened(helper,src)}
        if tag.startswith("dual"): result["source_exec"]=exec_main(src)
        runs={}
        for route,opts in [("flag",["--set-rpath","/trial","--output"]),("legacy",["set-rpath","--output"])]:
            out=d/f"{tag}-{route}.out"
            out.write_bytes(SENTINEL)
            out.chmod(0o755)
            cmd=[args.cli,*opts,out]
            if route=="legacy": cmd.append("/trial")
            cmd.append(src)
            p=run(cmd)
            data=out.read_bytes()
            info={"exit":p.returncode,"diagnostic":p.stderr.decode(errors="replace").strip(),"output_sha256":digest(data)}
            if p.returncode:
                assert data==SENTINEL,tag
            else:
                info["open"]=opened(helper,out)
                info["runpath"]=run([args.cli,"--print-rpath",out]).stdout.decode().strip()
                next_out=d/f"{tag}-{route}.twice"
                next_cmd=list(cmd)
                next_cmd[next_cmd.index(out)]=next_out
                next_cmd[-1]=out
                again=run(next_cmd)
                info["reissue_equal"]=again.returncode==0 and next_out.read_bytes()==data
                if tag.startswith("dual"): info["exec"]=exec_main(out)
            assert src.read_bytes()==raw
            runs[route]=info
        result["routes"]=runs
        evidence[tag]=result
    print(json.dumps({"binary_sha256":digest(args.cli.read_bytes()),"cases":evidence},sort_keys=True,indent=2))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--cli",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True)
    main(ap.parse_args())
