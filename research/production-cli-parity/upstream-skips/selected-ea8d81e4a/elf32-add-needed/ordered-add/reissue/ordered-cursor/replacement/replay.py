"""Rebuild three original-source certificates and compare the actual a75 and direct ordinary commands."""
import gzip, hashlib, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
sdk,lower,repo=(Path(v).resolve() for v in sys.argv[1:4])
def run(cmd,wd,env): return subprocess.check_output(cmd,cwd=wd,env=env,stderr=subprocess.STDOUT)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
nodes=json.load(gzip.open(here/"proofs.gz"))
def check(p,r):
    for ext,h in {".lean":r["source"],**r["facets"]}.items():
        assert sha(p.with_suffix(ext))==h,p.with_suffix(ext)
with tempfile.TemporaryDirectory(prefix="stored-cursor-replace-") as d:
    root=Path(d); work=root/"proof"; work.mkdir()
    env=dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=str(lower)+":"+str(work))
    for name,row in nodes.items():
        if name not in {"ReplaceSource","ReplacePublic","Unchanged"}:
            check(lower.joinpath(*name.split(".")),row)
    with tarfile.open(here/"fixtures.tar.gz") as a:
        for member in a:
            assert member.isfile() and "/" not in member.name
            (work/member.name).write_bytes(a.extractfile(member).read())
    for name in ["ReplaceSource","ReplacePublic","Unchanged"]:
        p=work/(name+".lean"); shutil.copy(here/p.name,p)
        run([sdk/"lean","-DwarningAsError=true","-o",p.with_suffix(".olean").name,p.name],work,env)
        check(p,nodes[name]); run([sdk/"leanchecker",name],work,env)
    for name,log in [("Cases","cases"),("IdentityCases","identity"),("Probe","probe"),("RunMain","main")]:
        assert run([sdk/"lean","-DwarningAsError=true",here/(name+".lean")],work,env)==(here/(log+".log")).read_bytes(),name
    # Copy only the affected two product modules by value. The immutable lower remains read-only.
    flat=root/"lean"; flat.mkdir(); imports=json.load(gzip.open(here/"alternate.gz"))
    for name in imports:
        p=Path(*name.split(".")); (flat/p).parent.mkdir(parents=True,exist_ok=True)
        for ext in {".lean",*nodes[name]["facets"]}:
            src=lower/p.with_suffix(ext); dst=flat/p.with_suffix(ext)
            if name in ("Patchelf.Main","Patchelf.CLI.Flags"): shutil.copyfile(src,dst)
            else:
                try: os.link(src.resolve(),dst)
                except OSError: shutil.copyfile(src,dst)
    (root/"version").write_bytes(subprocess.check_output(["git","-C",repo,"show","a75dad61c:version"]))
    run(["git","apply","-p1",str(here/"direct.patch")],root,env)
    env["LEAN_PATH"]=str(flat)
    for name in ["Patchelf.CLI.Flags","Patchelf.Main"]:
        p=Path(*name.split("."));run([sdk/"lean","-DwarningAsError=true","-o",p.with_suffix(".olean"),p.with_suffix(".lean")],flat,env)
        check(flat/p,imports[name])
    assert run([sdk/"lean","-DwarningAsError=true",here/"DirectCases.lean"],work,env)==(here/"direct-cases.log").read_bytes()
print("Verified source-returned files, actual writes, kernel theorems and the direct comparator.")
