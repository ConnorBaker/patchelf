"""Compare the public fitting qualifier and the file action on the same GNU inputs."""
import hashlib, importlib.util, os, shutil, struct, subprocess
from pathlib import Path

def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path); m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m);return m

def section(b,kind):
    off=struct.unpack_from("<Q",b,40)[0];stride,n=struct.unpack_from("<HH",b,58)
    return next(struct.unpack_from("<IIQQQQIIQQ",b,off+i*stride) for i in range(n)
                if struct.unpack_from("<I",b,off+i*stride+4)[0]==kind)

def two_records(pair):
    pair.mkdir()
    def run(*args,**kw):return subprocess.run(args,cwd=pair,check=True,**kw)
    (pair/"versions.map").write_text("PKG_1 { global: x; y; local: *; };")
    for fn,val in (("x",11),("y",31)):
        (pair/(fn+".c")).write_text(f"int {fn}(void) {{return {val};}}")
        run("cc","-shared","-nostdlib","-fPIC","-Wl,--version-script=versions.map","-Wl,-soname,lib"+fn+".so",fn+".c","-o","lib"+fn+".so")
    (pair/"use.c").write_text("extern int x(void),y(void);int answer(void){return x()+y();}")
    run("cc","-shared","-nostdlib","-fPIC","use.c","-L.","-lx","-ly","-Wl,-rpath,$ORIGIN","-o","good.so")
    code="import ctypes;print(ctypes.CDLL('./good.so').answer())"
    assert run("python3","-c",code,capture_output=True,text=True).stdout=="42\n"
    good=(pair/"good.so").read_bytes();v=section(good,0x6ffffffe);assert v[7]==2
    first=v[4];following=first+struct.unpack_from("<I",good,first+12)[0];assert first<following<first+v[5]
    bad=bytearray(good);struct.pack_into("<H",bad,following,2);malformed=pair/"malformed.so";malformed.write_bytes(bad)
    return malformed,v

def compare(work,repo,old,new):
    root=repo/"research/compact-editor/shared-path-inventory/fitting-private"
    pub=root/"acquisition/publication"
    fit=module("version_fit_fixture",root/"check.py")
    compound=module("compound_version_fixture",pub/"source-case/two-requests/compare.py")
    pkg=work/"fitting";pkg.mkdir()
    fit.providers(pkg);shutil.copytree(pkg/"new",pkg/"other")
    for name,delta in (("leading",0),("directory",8)):
        src=pkg/(name+".so");fit.build(pkg,src,0,False,True)
        _,va,_,_=fit.facts(src.read_bytes());fit.build(pkg,src,va+delta,False,True)
    private=pkg/"versioned-private";private.mkdir();compound.package(private,False)
    shared=pkg/"versioned-shared";shared.mkdir();compound.package(shared,True)
    malformed,v=two_records(pkg/"pair")
    cases=[(pkg/"leading.so","$ORIGIN/new"),(pkg/"directory.so","$ORIGIN/new"),(pkg/"directory.so","$ORIGIN/other"),
           (private/"source.so","$ORIGIN/new"),(shared/"source.so","$ORIGIN/new"),(malformed,"$ORIGIN/new")]
    expected=[
        ("qualified",0),("refused original mapped reader observes a changed byte",0),("qualified",0),
        ("qualified",0),("refused different named dependency/path roster",0),("refused unsupported version record revision",1),
    ]
    for (file,request),(status,code) in zip(cases,expected,strict=True):
        results=[]
        for editor in [old,new]:
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in [editor/"proofs/.lake/build/lib/lean",editor/".lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))
            predicted=pkg/"predicted.so";predicted.write_bytes(b"sentinel")
            env.update(FIT_ELF=str(file),FIT_PATH=request,FIT_RESULT=str(predicted))
            q=subprocess.run(["lean",pub/"source-case/Probe.lean"],env=env,capture_output=True,text=True,check=True)
            dest=pkg/"normal.so";dest.write_bytes(b"sentinel")
            cmd=subprocess.run([editor/".lake/build/bin/patchelf","--set-rpath",request,"--output",dest,file],capture_output=True)
            results.append((q.stdout.strip(),predicted.read_bytes(),cmd.returncode,cmd.stderr,dest.read_bytes()))
            if q.stdout.strip()=="qualified":assert cmd.returncode==0 and predicted.read_bytes()==dest.read_bytes()
        assert results[0]==results[1],file
        assert (results[0][0],results[0][2])==(status,code),(file,results[0][0],results[0][2])
        if status!="qualified":assert results[0][1]==b"sentinel"
        if code:assert results[0][4]==b"sentinel"
        print(file.relative_to(pkg),request,results[0][0],results[0][2],hashlib.sha256(results[0][4]).hexdigest())
    for editor in [old,new]:
        dest=pkg/"guard";dest.write_bytes(b"sentinel")
        proc=subprocess.run([editor/".lake/build/bin/patchelf","--print-needed","--replace-needed","libx.so","liby.so","--output",dest,malformed],capture_output=True)
        assert proc.stdout==b"libx.so\nliby.so\n" and proc.returncode==1 and proc.stderr==b"patchelf: unsupported version record revision\n" and dest.read_bytes()==b"sentinel"
    return [(pkg/"pair/good.so",v[4],v[5],v[7],v[4]+4,"need"),(malformed,v[4],v[5],v[7],v[4]+4,"need")]
