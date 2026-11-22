"""Compare ordinary ADD on GNU-linked freestanding AArch64 shared objects with an entry point."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import tempfile

def run(argv, modules=None):
    env={"PATH":os.defpath,"LC_ALL":"C"}
    if modules:
        env["LEAN_PATH"]=str(modules)
    return subprocess.run(argv,env=env,capture_output=True,text=True,timeout=30)

def read_path(file):
    proc=run(["readelf","-dW",file])
    proc.check_returncode()
    return [line.strip().split("[",1)[1].rsplit("]",1)[0] for line in proc.stdout.splitlines() if "(RUNPATH)" in line]

def table_and_pool(source):
    dynamic, = [r for _,r in headers(source) if r[0]==2]
    rows=[]
    for pos in range(dynamic[2],dynamic[2]+dynamic[5],16):
        tag, val=struct.unpack_from("<QQ",source,pos)
        rows.append((tag,val))
        if tag==0:
            break
    assert rows[-1][0]==0
    return [(dynamic[3],len(rows)*16),(dict(rows)[5],dict(rows)[10])]

def headers(data):
    offset=struct.unpack_from("<Q",data,32)[0]
    stride,count=struct.unpack_from("<HH",data,54)
    return [(i,struct.unpack_from("<IIQQQQQQ",data,i)) for i in range(offset,offset+stride*count,stride)]

def backed(data,addr,size):
    offsets={r[2]+addr-r[3] for _,r in headers(data) if r[0]==1 and r[3]<=addr and addr+size<=r[3]+r[5]}
    if len(offsets)!=1:
        return None
    at,=offsets
    return data[at:at+size]

def trial(lean, main, baseline, candidate, native=None):
    records={}
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    with tempfile.TemporaryDirectory(prefix="elf-freestanding-") as td:
        root=Path(td)
        asm=root/"exit.s"
        obj=root/"exit.o"
        asm.write_text(".text\n.global _start\n.type _start,%function\n_start:\n mov x0,#43\n mov x8,#93\n svc #0\n.size _start,.-_start\n")
        run(["as",asm,"-o",obj]).check_returncode()
        for page in (4096,65536):
            for initial in ([],["-rpath","/old"]):
                for relro in ("relro","norelro"):
                    key=f"{page}-{bool(initial)}-{relro}"
                    src=root/key
                    run(["ld","-shared","--build-id=none","-z",f"max-page-size={page}","-z",relro,
                         "-e","_start",*initial,"-o",src,obj]).check_returncode()
                    assert run([src]).returncode==43
                    source=src.read_bytes()
                    assert not any(r[0]==3 for _,r in headers(source))
                    roots=table_and_pool(source)
                    old=[backed(source,*r) for r in roots]
                    assert all(x is not None for x in old)
                    records[key]=dict(old_table_pool=roots,original=hashlib.sha256(source).hexdigest(),source_path=read_path(src))
                    commands=[("baseline",baseline),("candidate",candidate)]
                    if native:
                        commands.append(("native",None))
                    for role, modules in commands:
                        dest=root/(key+"-"+role)
                        command=[lean,"--run",main] if modules else [native]
                        p=run([*command,"--add-rpath","$ORIGIN/lib","--output",dest,src],modules)
                        item=dict(command=p.returncode,diagnostic=p.stderr.strip(),published=dest.exists())
                        if p.returncode==0:
                            body=dest.read_bytes()
                            item["old_table_pool_identical"]=[backed(body,*r)==v for r,v in zip(roots,old)]
                            item.update(sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),
                                        exit=run([dest]).returncode,path=read_path(dest))
                        records[key][role]=item
                    if native:
                        assert records[key]["native"]==records[key]["baseline"]
                    assert src.read_bytes()==source
    return records
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("lean","main","baseline","candidate"):
        parser.add_argument(arg,type=Path)
    parser.add_argument("native",type=Path,nargs="?")
    print(json.dumps(trial(**vars(parser.parse_args())),indent=2))
