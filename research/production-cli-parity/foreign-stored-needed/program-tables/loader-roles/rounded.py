"""Re-use the direct native program/header probe from the acquired-role trial."""
import argparse,json,resource,subprocess
from pathlib import Path
from replay import HERE, ROW, SENTINEL, ph, sections, descriptor, run, digest
from processes import actual
import struct

def fixture(seed,dst,case):
    data=bytearray(seed.read_bytes()); off,count=ph(data)
    old=[ROW.unpack_from(data,off+i*ROW.size) for i in range(count)]
    alt=sections(data)[b".alternative"]
    same=case=="same"
    payload=case=="payload"
    kind=0x63a86cb6 if case=="cache" else 0x67123456
    name=b"NixOS\0" if case=="cache" else b"VEND\0"
    desc=descriptor(kind)
    record=struct.pack("<III",len(name),len(desc),kind)+name
    record+=bytes(-len(record)%4)+desc
    at,va=(0x20210,0x30210) if payload else (alt[4]+1024,alt[3]+1024)
    # Both new headers follow the original LOADs in ascending address order.
    # The first owns the same file table again, giving Linux its last VA.
    # The second maps a page over this VA without containing its first byte.
    keep=[row for row in old if row[0] not in (4,0x6474e550)]
    n=0x100 if payload else 1
    keep += [(1,4,0,0x30000,0x30000,0x400,0x400,65536),
             (1,4,0x100 if same else 0x20100,0x30100,0x30100,n,n,65536)]
    assert len(keep)==count
    for i,row in enumerate(keep): ROW.pack_into(data,off+i*ROW.size,*row)
    if not same:
        data+=bytes(0x21000-len(data))
        data[0x20000+off:0x20000+off+count*ROW.size]=data[off:off+count*ROW.size]
        ROW.pack_into(data,0x20000+off+(count-1)*ROW.size,4,4,0x400,va,va,len(record),len(record),4)
        data[at:at+len(record)]=record
    dst.write_bytes(data);dst.chmod(0o755)

def main(a):
    d=a.work.resolve();d.mkdir(exist_ok=False)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    helper=d/"reader";seed=d/"source"
    subprocess.run(["cc","-DOPEN_OBJECT","-o",helper,HERE/"observe.c","-ldl"],check=True)
    subprocess.run(["cc","-fPIC","-nostdlib","-ffreestanding","-fno-stack-protector","-shared",
                   "-Wl,-e,_start,-rpath,/original-search-path","-o",seed,HERE/"observe.c",HERE/"owner.c"],check=True)
    cases={}
    obs=lambda f:[actual([],f),actual([helper],f)]
    for variant in ["same","table","payload","cache"]:
        src=d/variant;fixture(seed,src,variant)
        for suffix in (b"",b"TRAILER\xff\0ABCD"):
            img=src.read_bytes()+suffix;inp=d/(variant+str(len(suffix)))
            inp.write_bytes(img);inp.chmod(0o755);old=obs(inp)
            for route in ("flag","legacy"):
                name=inp.name+'-'+route;out=d/name
                out.write_bytes(SENTINEL);out.chmod(0o755)
                args=([a.cli,"--set-rpath","/trial","--output",out,inp] if route=='flag'
                      else [a.cli,"set-rpath","--output",out,"/trial",inp])
                r=run(args)
                note={"source":digest(img),"before":old,"exit":r.returncode,"diagnostic":r.stderr.decode().strip()}
                actual_out=out.read_bytes()
                if r.returncode: assert actual_out==SENTINEL,name
                else:
                    after=obs(out)
                    note.update(output=digest(actual_out),after=after,same=old==after,
                                size_preserved=len(actual_out)==len(img),suffix_ok=not suffix or
                                (actual_out.endswith(suffix) and actual_out.count(suffix)==1),
                                path=run([a.cli,"--print-rpath",out]).stdout.decode().strip())
                assert inp.read_bytes()==img
                cases[name]=note
    print(json.dumps({"cli":digest(a.cli.read_bytes()),"cases":cases},indent=2,sort_keys=True))
if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--cli",type=Path,required=True)
    ap.add_argument("--work",type=Path,required=True);main(ap.parse_args())
