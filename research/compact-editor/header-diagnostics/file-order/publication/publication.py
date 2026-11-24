"""Exercise typed and CLI writers, raw argv, read failure and committed prefix effects."""
from pathlib import Path
import hashlib
import json
import os
import stat
import subprocess
import sys

w=Path.cwd()
sys.path.insert(0,str(w/"editor/tests"))
from comparison import ENV, library, libraries

pkg=w/"package"
pkg.mkdir(exist_ok=True)
if not (pkg/"load").exists():
    libraries(pkg)
    for dest,number in (("a",31),("b",79)):
        (pkg/dest).mkdir()
        library(pkg/dest/"libanswer.so",f"int answer(void) {{ return {number}; }}","-Wl,-soname,libanswer.so")
    library(pkg/"original.so","extern int answer(void); int observe(void){return answer();}",
            "-Wl,--enable-new-dtags,-rpath,$ORIGIN/a","-L"+str(pkg/"a"),"-lanswer")
src=pkg/"original.so"
base=src.read_bytes()
new=b"$ORIGIN/b"

def invoke(*args):
    return subprocess.run(args,env=ENV,cwd=pkg,capture_output=True)

def normalize(b):
    return b.decode("utf-8","backslashreplace").replace(str(w),"$WORK")

def guest(src):
    r=invoke(pkg/"load",src)
    assert r.returncode==0, r.stderr
    return int(r.stdout.strip())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def diagnostic(stderr):
    return stderr.split(b"patchelf: ",1)[-1]

tools={"upstream":w/"upstream/patchelf","selected":w/"selected","candidate":w/"editor/.lake/build/bin/patchelf"}
check={}
for mode,name in (("text",b"result"),("raw",b"result-\xff")):
    alias=os.fsdecode(name)
    full=pkg/(alias+"-full")
    if not full.is_symlink(): full.symlink_to("/dev/full")
    directory=name+b"-directory"
    (pkg/os.fsdecode(directory)).mkdir(exist_ok=True)
    for kind,destination in (("open",name+b"/missing/out"),("directory",directory),("write",os.fsencode(full.name)),("read",name+b"/no-input")):
        row={}
        for label,tool in tools.items():
            args=[b"--debug",b"--print-rpath",b"--set-rpath",new]
            args += [destination] if kind=="read" else [b"--output",destination,src]
            p=invoke(tool,*args)
            assert p.returncode==1 and p.stdout==(b"" if kind=="read" else b"$ORIGIN/a\n")
            assert src.read_bytes()==base and guest(src)==31
            error=diagnostic(p.stderr)
            if kind!="read":
                assert b"writing "+destination+b"\n" in p.stderr
                if label!="selected" or mode=="raw":
                    wanted={"open":b"open: No such file or directory\n","directory":b"open: Is a directory\n",
                            "write":b"write: No space left on device\n"}[kind]
                    assert error==wanted,(label,error)
            row[label]={"error":normalize(error),"stdout":normalize(p.stdout),"status":p.returncode}
        if kind=="read":
            assert row["upstream"]==row["selected"]==row["candidate"]
        else:
            assert row["upstream"]==row["candidate"]
        check[kind+"-"+mode]=row
    for label,tool in tools.items():
        dst=pkg/(alias+"-out")
        if dst.exists(): dst.unlink()
        mask=os.umask(0o027)
        try: copy=invoke(tool,"--print-rpath","--set-rpath",new,"--output",os.fsencode(dst.name),src)
        finally: os.umask(mask)
        assert copy.returncode==0 and copy.stdout==b"$ORIGIN/a\n" and not copy.stderr
        assert guest(dst)==79 and guest(src)==31 and src.read_bytes()==base
        assert stat.S_IMODE(dst.stat().st_mode)==0o750
        check.setdefault("success-"+mode,{})[label]={"sha256":sha(dst),"mode":"0750","guest":79}
for label,tool in tools.items():
    first=pkg/"first.so";last=pkg/"last.so"
    for path in (first,last):
        path.write_bytes(base);os.utime(path,ns=(10**9,10**9))
    p=invoke(tool,"--print-rpath","--set-rpath",new,first.name,"missing-input",last.name)
    assert p.stdout==b"$ORIGIN/a\n" and p.returncode==1
    assert guest(first)==79 and guest(last)==31 and last.read_bytes()==base
    assert first.stat().st_mtime_ns!=10**9 and last.stat().st_mtime_ns==10**9
    check.setdefault("missing-after-edit",{})[label]={
        "stdout":normalize(p.stdout),"error":normalize(p.stderr),"changed_first":sha(first),
        "first_guest":79,"last_guest":31,"last_unchanged":True,
    }
for case in ("missing-after-edit","success-text","success-raw"):
    assert check[case]["selected"]==check[case]["candidate"]
for interface in ("direct","borrowed"):
    cases={}
    for kind,name in (("success","embed-"+interface),("open","missing-parent/child"),("write","result-full")):
        p=invoke(w/"embed",interface,kind,name)
        assert p.returncode==0,(p.returncode,p.stdout,p.stderr)
        if kind=="success": assert (pkg/name).read_bytes()==b"retained spelling"
        cases[kind]=normalize(p.stdout)
    check["embed-"+interface]=cases
assert check["embed-direct"]["open"]==check["embed-borrowed"]["open"]
assert check["embed-direct"]["write"]==check["embed-borrowed"]["write"]
print(json.dumps(check,indent=2))
