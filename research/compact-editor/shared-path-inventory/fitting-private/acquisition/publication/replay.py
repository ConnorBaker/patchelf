"""Rebuild the selected 1f43 command and proof, then move the GNU package."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
SOURCE = "1f43e6e48e1989841f9ccbb8baa2ff132c3d0ff2"
ONE = "4b933d7ce8da0920bf69ce280968ee1c1b7af951"
BATT = "4af7237d146261353907b06a01b6f3fc06cfa067"
NATIVE = "7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1"

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def git(repo, *args):
    return run("git", "-C", repo, *args, capture_output=True).stdout

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

POSIX = "dddfd3e8ff7a36963247fffe8920ee9b97792136"
POSIX_NATIVE = "a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19"

def denied_write(tool, src):
    blocked = src.with_name("read-only.so")
    shutil.copyfile(src,blocked)
    blocked.chmod(0o444)
    if os.access(blocked,os.W_OK):
        return
    r = subprocess.run([tool,"--set-rpath","$ORIGIN/new",blocked],capture_output=True)
    assert r.returncode == 1 and not r.stdout and b"permission denied" in r.stderr and os.fsencode(blocked) in r.stderr
    assert blocked.read_bytes() == src.read_bytes()
    print("read-only in-place SET returned 1 with the permission diagnostic and original file")

def exercise(temp, editor, env, native):
    spec = importlib.util.spec_from_file_location("fit_package", HERE.parents[1]/"check.py")
    fix = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fix)
    install = temp/"install"
    install.mkdir()
    fix.providers(install)
    shutil.copytree(install/"new", install/"other")
    tool = editor/".lake/build/bin/patchelf"
    assert digest(tool) == native
    for label,delta,before in [("leading",0,36),("directory",8,111)]:
        src = install/(label+".so")
        fix.build(install,src,0,False,True)
        _,va,_,_ = fix.facts(src.read_bytes())
        fix.build(install,src,va+delta,False,True)
        assert fix.guest(src) == (17,before)
    if native == POSIX_NATIVE:
        denied_write(tool,install/"leading.so")
    cases = [("leading","new",36,True),("directory","new",111,False),("directory","other",111,True)]
    published = []
    for label,directory,before,fits in cases:
        src = install/(label+".so")
        request = "$ORIGIN/"+directory
        proposal = install/(label+"-"+directory+"-prediction.so")
        check = run("lean","-j1","--run","Check.lean",src,request,proposal,cwd=temp,env=env,capture_output=True,text=True)
        assert check.stdout.rstrip().endswith("true/true" if fits else "false/false")
        print(label,directory,check.stdout.strip())
        for keep in [False,True]:
            compared = []
            for printed in [False,True]:
                out = install/f"{label}-{directory}-{keep}-{printed}.so"
                out.write_bytes(b"sentinel")
                flags = (["--no-clobber-old-sections"] if keep else []) + (["--print-rpath"] if printed else [])
                r = subprocess.run([tool,*flags,"--set-rpath",request,"--output",out,src],capture_output=True)
                assert r.stdout == ((fix.OLD+"\n").encode() if printed else b"")
                compared.append(out.read_bytes())
                if keep and not fits:
                    assert r.returncode == 1 and b"original pathname has a retained reader" in r.stderr
                    assert compared[-1] == b"sentinel"
                else:
                    assert r.returncode == 0 and not r.stderr
                    assert (compared[-1] == proposal.read_bytes()) == fits
                    assert run(tool,"--print-rpath",out,capture_output=True).stdout == (request+"\n").encode()
                    published.append((out.name,directory,before))
            assert compared[0] == compared[1]
            print(" keep",keep,"publication",hashlib.sha256(compared[0]).hexdigest() if not keep or fits else "refused/sentinel")
    moved = temp/"moved"
    install.rename(moved)
    for name,directory,before in published:
        assert fix.guest(moved/name) == (29,before)
        provider = moved/directory/"libfit.so"
        provider.rename(moved/"withdrawn")
        assert fix.guest(moved/name) is None
        (moved/"withdrawn").rename(provider)
    print(len(published),"published files bound the moved provider and retained their original subscribed byte; withdrawal failed to load")

def main(temp,args):
    product = temp/"editor"
    product.mkdir()
    run("tar","-xf","-","-C",product,input=git(ROOT,"archive",(POSIX if args.posix else SOURCE)+":editor"))
    if args.product:
        for file in product.rglob("*.lean"):
            assert (args.product/file.relative_to(product)).read_bytes() == file.read_bytes()
        for n in ("lean-toolchain", "Editor/output.cpp" if args.posix else "Editor/output.c"):
            assert (args.product/n).read_bytes() == (product/n).read_bytes()
        product = args.product
    else:
        run("lake","build","patchelf",cwd=product)
    env = dict(os.environ,LEAN_PATH=str(temp)+":"+str(product/".lake/build/lib/lean"))
    for module in ["Batteries/Lean/LawfulMonad","Batteries/Tactic/OpenPrivate"]:
        path = temp/(module+".lean")
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(git(args.batteries,"show",BATT+":"+module+".lean"))
    (temp/"OneInput.lean").write_bytes(git(ROOT,"show",(POSIX if args.posix else ONE)+":editor/proofs/OneInput.lean"))
    shutil.copyfile(HERE.parents[2]/"no-clobber/owner-move/source-proof/Frame.lean", temp/"Frame.lean")
    run("patch","-s","-o",temp/"Reader.lean",HERE.parent/"DirectFrame.lean",HERE/"image.patch",cwd=temp)
    for module in ["Winner","Source","Public","Roster","Complete","Check","Audit"]:
        shutil.copyfile(HERE/(module+".lean"),temp/(module+".lean"))
    if args.posix:
        run("patch","-s","Public.lean",HERE/"posix.patch",cwd=temp)
    for module in ["Batteries/Lean/LawfulMonad","Batteries/Tactic/OpenPrivate","OneInput","Winner","Source",
                   "Public","Roster","Complete","Frame","Reader","Check","Audit"]:
        budget = ["-DmaxHeartbeats=1500000"] if args.posix and module == "Source" else []
        run("lean","-j1",*budget,"-DwarningAsError=true","-o",module+".olean",module+".lean",cwd=temp,env=env)
    run("leanchecker","--fresh","Audit",cwd=temp,env=env)
    exercise(temp,product,env,POSIX_NATIVE if args.posix else NATIVE)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--posix",action="store_true",help="rebind all laws to the normal byte-argv entry at dddfd3e8f")
    parser.add_argument("--product",type=lambda p: Path(p).resolve(),help="reuse the exact built 1f43 editor")
    parser.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    with tempfile.TemporaryDirectory(prefix="patchelf-fitting-file-") as work:
        main(Path(work),parser.parse_args())
