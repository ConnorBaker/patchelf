"""Observe a loader name made from DT_STRSZ through a real first RUNPATH insertion."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE/"fitting-package.py"))
package, rows, interp = shared["package"],shared["rows"],shared["alias"]["interp"]


def replay(work,args):
    old = work/"original-long-interpreter"
    (_,_,_),(_,marked,slack) = shared["sources"](work,old,work/"B")
    data = bytearray(marked.read_bytes())
    ip,nominal,_,width = interp(data)
    dyn, = [s for _,s in rows(data)[0] if s[0]==2]
    cell, = [i+8 for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from("<Q",data,i)[0]==10]
    addr = dyn[3]+cell-dyn[2]
    term = lambda b,i: bytes(b[i:b.index(0,i)])
    name = term(data,cell)
    assert name and b"/" not in name and b"\0" not in name and len(name)+1<width
    struct.pack_into("<QQ",data,ip+16,addr,addr)
    src,head,alt = (work/n for n in ("split","first","alternate"))
    src.write_bytes(data)
    package.run(args.trial,"--set-interpreter",name,"--set-execstack","--output",head,src)
    assert interp(head.read_bytes())[2]==addr
    wire,request = work/"name",work/"path"
    wire.write_bytes(name)
    request.write_bytes(package.RUNPATH.encode())
    setup = ["--setup",args.setup] if args.setup else []
    subprocess.run([args.lean,*setup,"-DwarningAsError=true","--run",HERE/"FittingContinuation.lean",
                    src,wire,request,alt],check=True)
    assert interp(alt.read_bytes())[2]!=addr
    lib = work/"p"
    lib.mkdir()
    shutil.copy2(work/"build"/package.OLD,lib/package.OLD)
    for input_file,stable in ((head,False),(alt,True)):
        output = work/(input_file.name+"-path")
        package.run(args.selected,"--set-rpath",package.RUNPATH,"--output",output,input_file)
        changed = term(output.read_bytes(),cell)
        assert changed!=name and package.path(output)==[package.RUNPATH.encode()]
        for file,registry in ((input_file,name),(output,name if stable else changed)):
            b=file.read_bytes()
            _,offset,va,n=interp(b)
            load, = [p for _,p in rows(b)[0] if p[0]==1 and p[3]<=va<p[3]+p[5]]
            assert term(b,load[2]+va-load[3])==registry
            assert n==width and offset==nominal and term(b,nominal)==name and b[nominal+n-1]==0
            assert shared["alias"]["named_interp"](b)[1]==name+b"\0"
            assert [(p[1]&1) for _,p in rows(b)[0] if p[0]==0x6474e551]==[1]
            file.chmod(0o755)
            for now in ({},{"LD_BIND_NOW":"1"}):
                alias=os.path.join(os.fsencode(work),name)
                os.symlink(b"/lib/ld-linux-aarch64.so.1",alias)
                try:
                    env=package.ENV | now | ({"LD_LIBRARY_PATH":str(lib)} if file==input_file else {})
                    process=subprocess.run([file,name,changed,name],cwd=work,env=env,capture_output=True,check=True)
                finally:
                    if os.path.lexists(alias): os.unlink(alias)
                z,provider,seen=process.stdout.decode().splitlines()
                version,provider_file=provider.split(" ",1)
                assert Path(z).samefile(package.ZLIB) and version=="1.3.2" and Path(provider_file).samefile(lib/package.OLD)
                assert tuple(map(int,seen.split()))==(int(registry==name),int(registry==changed),slack,width)
        print(input_file.name,hex(addr),name.hex(),changed.hex(),len(data),output.stat().st_size,stable)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for opt in ("trial","selected","lean","setup"):
        cli.add_argument("--"+opt,type=lambda p:Path(p).resolve(),required=opt!="setup")
    with TemporaryDirectory(prefix="elf-interp-wire.") as d:
        replay(Path(d),cli.parse_args())
