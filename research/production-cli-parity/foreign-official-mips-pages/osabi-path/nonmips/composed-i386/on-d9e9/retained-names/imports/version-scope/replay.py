"""Exercise the actual grouped guard and contrast its per-relocation and startup observations."""
import argparse
from pathlib import Path
import hashlib
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
sys.dont_write_bytecode=True
from patches import adjusted

here=Path(__file__).resolve().parent
def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    parser=argparse.ArgumentParser()
    for key in ("lean","product"):
        parser.add_argument("--"+key,required=True,type=Path)
    parser.add_argument("--guest-tools",type=Path)
    args=parser.parse_args()
    lean=args.lean.resolve(); product=args.product.resolve()
    env=dict(os.environ,LEAN_PATH=str(product))
    def git(spec):
        return subprocess.check_output(["git","-C",here,"show",spec])
    assert (product/"Patchelf/CLI/Flags.lean").read_bytes()==git("253b2a83e:lean/Patchelf/CLI/Flags.lean")
    cases=runpy.run_path(here.parent.parent.parent/"cases.py")
    newcase=runpy.run_path(here.parent.parent/"pool-users/generate.py")["case"]
    with tempfile.TemporaryDirectory(prefix="gnu-version-scope-") as tmp:
        w=Path(tmp)
        cases["sources"](w)
        (w/"Driver.lean").write_text("import Patchelf.Main\n")
        def read(a,b,imports,demands):
            result=subprocess.check_output([lean,"--run",here/"Scope.lean",a,b,imports,demands],cwd=w,env=env,text=True)
            if b in ("normal","unselected.out"):print(result.strip())
            print(a,b,"imports",imports,"demands",demands)
        def grouped(name,argv,status):
            rc,out,err,record=cases["run"](lean,product,w,argv,name)
            assert rc==status and not out and record["sentinel"]==bool(status),(rc,out,err,record)
            if status:assert err=="patchelf: path edit changes an i386 relocated import\n"
            else:assert not err
            print("normal argv",name,rc,record["sha256"])
            return (w/"out").read_bytes()
        data=(w/"i386").read_bytes()
        out=grouped("i386",["--set-os-abi","linux","--set-rpath","$ORIGIN/libs"],0)
        assert sha(out)=="729a1f08296ef9ae6f1f48b9b115dbc6641b622affc85848f27353cce131d466"
        (w/"normal").write_bytes(out)
        read("i386","normal","yes","yes")
        alias=newcase(data,"aux")
        for kind,source,rc in [("enrolled",alias,1),("partial",adjusted(alias,"partial"),1),
                               ("unselected",adjusted(alias,"unselected"),0)]:
            (w/kind).write_bytes(source)
            actual=grouped(kind,["--set-os-abi","linux","--force-rpath","--set-rpath",".6"],rc)
            if not rc:
                (w/(kind+".out")).write_bytes(actual)
                read(kind,kind+".out","yes","no")
        for edit,match,decl in [("wrong-hash","no","no"),("weak","yes","no"),("renumber","yes","no"),
                                ("used-high","no","yes"),("unused-cell","yes","yes"),("unselected","no","yes")]:
            (w/("edit-"+edit)).write_bytes(adjusted(out,edit))
            read("normal","edit-"+edit,match,decl)
        start=(w/"edit-unselected").read_bytes()
        bad=adjusted(start,"wrong-hash")
        (w/"bad-unused").write_bytes(bad)
        (w/"weak-unused").write_bytes(adjusted(bad,"weak"))
        read("edit-unselected","bad-unused","yes","no")
        read("bad-unused","weak-unused","yes","no")
        if args.guest_tools:
            tools=args.guest_tools.resolve()
            qemu=tools/"usr/bin/qemu-i386-static"; lib=tools/"usr/i686-linux-gnu/lib"
            (w/"guest/lib").mkdir(parents=True); (w/"libs").mkdir()
            shutil.copyfile(lib/"ld-linux.so.2",w/"guest/lib/ld-linux.so.2")
            shutil.copyfile(lib/"libc.so.6",w/"libs/libc.so.6")
            for name,status,warning in [("normal",0,False),("edit-renumber",0,False),("edit-used-high",0,False),
                                    ("edit-wrong-hash",1,False),("edit-unselected",0,False),("bad-unused",1,False),("weak-unused",0,True)]:
                f=w/name; f.chmod(0o755)
                guest_env={k:v for k,v in os.environ.items() if not k.startswith(("LD_","QEMU_"))}
                r=subprocess.run([qemu,"-L",w/"guest","./"+name],cwd=w,env=guest_env,capture_output=True)
                assert r.returncode==status and r.stdout==(b"" if status else b"Hello world\n")
                assert (b"weak version" in r.stderr)==warning
                assert (b"not found" in r.stderr)==bool(warning or status)
                print("guest",name,status,r.stdout.decode().strip(),r.stderr.decode().strip().replace(str(w),"PACKAGE"))
if __name__=="__main__":main()
