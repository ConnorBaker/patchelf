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


def source(work):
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
    src = work/"split"
    src.write_bytes(data)
    return src,old,slack,dyn,cell


def replay(work,args):
    src,old,slack,dyn,cell = source(work)
    data = src.read_bytes()
    ip,nominal,addr,width = interp(data)
    term = lambda b,i: bytes(b[i:b.index(0,i)])
    name = term(data,cell)
    head,alt = work/"first",work/"alternate"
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
    def observe(file,kernel,registry,changed,stack,has_path):
        b=file.read_bytes()
        _,offset,va,n=interp(b)
        load, = [p for _,p in rows(b)[0] if p[0]==1 and p[3]<=va<p[3]+p[5]]
        assert term(b,load[2]+va-load[3])==registry
        assert n==width and offset==nominal and term(b,nominal)==kernel and b[nominal+n-1]==0
        assert shared["alias"]["named_interp"](b)[1]==kernel+b"\0"
        assert [(p[1]&1) for _,p in rows(b)[0] if p[0]==0x6474e551]==[stack]
        assert package.path(file)==([package.RUNPATH.encode()] if has_path else [])
        file.chmod(0o755)
        for now in ({},{"LD_BIND_NOW":"1"}):
            alias=os.path.join(os.fsencode(work),kernel)
            os.symlink(b"/lib/ld-linux-aarch64.so.1",alias)
            try:
                env=package.ENV | now | ({} if has_path else {"LD_LIBRARY_PATH":str(lib)})
                process=subprocess.run([file,name,changed,kernel],cwd=work,env=env,capture_output=True,check=True)
            finally:
                if os.path.lexists(alias): os.unlink(alias)
            z,provider,seen=process.stdout.decode().splitlines()
            version,provider_file=provider.split(" ",1)
            assert Path(z).samefile(package.ZLIB) and version=="1.3.2" and Path(provider_file).samefile(lib/package.OLD)
            assert tuple(map(int,seen.split()))==(int(registry==name),int(registry==changed),slack,width)

    for input_file,stable in ((head,False),(alt,True)):
        output = work/(input_file.name+"-path")
        package.run(args.selected,"--set-rpath",package.RUNPATH,"--output",output,input_file)
        changed = term(output.read_bytes(),cell)
        assert changed!=name and package.path(output)==[package.RUNPATH.encode()]
        observe(input_file,name,name,changed,True,False)
        observe(output,name,name if stable else changed,changed,True,True)
        print(input_file.name,hex(addr),name.hex(),changed.hex(),len(data),output.stat().st_size,stable)

    kernel=os.fsencode(old)
    observe(src,kernel,name,changed,False,False)
    path_args=["--set-rpath",package.RUNPATH]
    header_args=["--set-interpreter",name,"--set-execstack"]
    for setters in (path_args+header_args,header_args+path_args):
        dest=work/"mixed"
        dest.write_bytes(b"previous")
        result=subprocess.run([args.trial,"--print-interpreter","--print-rpath",*setters,"--output",dest,src],
                              capture_output=True)
        assert result.returncode==1 and result.stdout==kernel+b"\n" and dest.read_bytes()==b"previous"
        assert b"combined dynamic edit has no retained program-header derivation" in result.stderr
    first=work/"path-first"
    assert package.run(args.selected,"--print-rpath",*path_args,"--output",first,src).stdout==b"\n"
    observe(first,kernel,changed,changed,False,True)
    for explicit in (False,True):
        output=work/"then-header"
        flags=header_args if explicit else ["--set-execstack"]
        assert package.run(args.trial,"--print-interpreter",*flags,"--output",output,first).stdout==kernel+b"\n"
        observe(output,name if explicit else kernel,name if explicit else changed,changed,True,True)
    for setters in (path_args+["--set-execstack"],["--set-execstack"]+path_args):
        out=work/"masked"
        query=package.run(args.trial,"--print-interpreter","--print-rpath","--print-execstack",
                          *setters,"--output",out,src)
        assert query.stdout==kernel+b"\n\nexecstack: -\n" and out.read_bytes()==first.read_bytes()

    # Add a one-byte SHN_ABS/STT_OBJECT to the original static symbol table.
    # The compiled absolute slack read and its original STT_OBJECT stay enrolled.
    ph,sections=rows(data)
    first_load=next(e for _,e in ph if e[0]==1 and e[2]<=ip<e[2]+e[5])
    ptr=first_load[3]+ip+16-first_load[2]
    sym=next(s for _,s in sections if s[1]==2)
    strings=sections[sym[6]][1][4]
    at=next(i for i in range(sym[4],sym[4]+sym[5],sym[9]) if
            data.startswith(b"_edata\0",strings+struct.unpack_from("<I",data,i)[0]))
    assert data[at+4]&15==0
    path_data=first.read_bytes()
    cell29, = [i+8 for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from("<Q",path_data,i)[0]==29]
    origins=[p[3]+cell29-p[2] for _,p in rows(path_data)[0] if p[0]==1 and p[2]<=cell29<p[2]+p[5]]
    assert len(origins)==2 and term(path_data,cell29)==name
    for label,watch,expected in (("plain",None,origins[0]),("pointer0",ptr,None),("pointer1",ptr+1,None),
                                 ("pointer2",ptr+2,origins[1]),("pointer3",ptr+3,origins[0]),
                                 ("size0",addr,None),("size2",addr+2,origins[0])):
        original,output=work/(label+".in"),work/(label+".out")
        raw=bytearray(data)
        if watch is not None: struct.pack_into("<BBHQQ",raw,at+4,0x11,0,0xfff1,watch,1)
        original.write_bytes(raw)
        observe(original,kernel,name,changed,False,False)
        result=subprocess.run([args.lean,*setup,"-DwarningAsError=true","--run",HERE/"FittingContinuation.lean",
                               "keep-registered",original,request,output],capture_output=True)
        if expected is None:
            assert result.returncode==1 and b"no retained registration" in result.stderr and not output.exists()
        else:
            assert result.returncode==0,result.stderr
            assert interp(output.read_bytes())[2]==expected
            observe(output,kernel,name,changed,True,True)
        print(label,hex(watch) if watch else "-",hex(expected) if expected else "refused")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for opt in ("trial","selected","lean","setup"):
        cli.add_argument("--"+opt,type=lambda p:Path(p).resolve(),required=opt!="setup")
    with TemporaryDirectory(prefix="elf-interp-wire.") as d:
        replay(Path(d),cli.parse_args())
