"""Replay the four cee public families on one exact 912 direct Main prefix."""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
previous = here.parent / "joined-ceeccc32"
c5 = here.parent / "joined-c5b5a9143"
product = "912e9c71f720acba80fd6ded84fa51b76ca7d18b"
def load(p): return json.load(gzip.open(p))
def digest(p): return hashlib.file_digest(p.open("rb"),"sha256").hexdigest()
def checked(text,old,new):
    assert old in text,old
    return text.replace(old,new)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for key in ("repo","sdk","lower"): ap.add_argument("--"+key,type=Path,required=True)
    ap.add_argument("--native",type=Path)
    ap.add_argument("--check-inputs",action="store_true",help="Verify the common product tier and reconstruct every historical research source without a research rebuild.")
    args=ap.parse_args()
    repo,sdk,donor=map(Path.resolve,(args.repo,args.sdk,args.lower))
    def git(path):return subprocess.check_output(["git","-C",repo,"show",product+":"+path])
    def run(argv, cwd, env):
        result = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout)
            result.check_returncode()
        return result.stdout
    env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ["PATH"],PROOF_SDK=str(sdk))
    proot=repo/"research/production-cli-parity/provider-name-retention/source-public/integrated-b192"
    main=load(here/"main.gz")
    with tempfile.TemporaryDirectory(prefix="historical-command-912-") as tmp:
        d=Path(tmp); l=d/"lower"; env["PREFIX_INPUT"]=str(d/"public/original.elf")
        with tarfile.open(c5/"sources.tar.gz") as archive: archive.extractall(d,filter="data")
        for m,r in main.items():
            p=Path(*m.split("."))
            if m.startswith("Patchelf."): assert git("lean/"+str(p.with_suffix(".lean")))==(donor/p.with_suffix(".lean")).read_bytes()
            assert all(main[n]["facets"][".olean"]==h for n,h in r["direct"].items())
            for ext,h in {".lean":r["source"],**r["facets"]}.items():
                f=p.with_suffix(ext); assert digest(donor/f)==h
                target=l/f;target.parent.mkdir(parents=True,exist_ok=True);target.unlink(missing_ok=True)
                try:os.link((donor/f).resolve(),target)
                except OSError:shutil.copyfile(donor/f,target)
        one=Path("Patchelf/Elf/PathRoleRequest")
        run([sdk/"lean","-DwarningAsError=true","-o",one.with_suffix(".olean"),one.with_suffix(".lean")],l,env|{"LEAN_PATH":str(l)})
        low=load(here/"lower.json.gz")
        for m,r in low.items():
            p=Path(*m.split("."))
            for ext,h in {".lean":r["source"],**r["facets"]}.items(): assert digest(l/p.with_suffix(ext))==h
        shutil.copyfile(here/"lower.json.gz",d/"lower.json.gz")
        for f in ["build.py","audit.py","focus.py"]:shutil.copyfile(c5/f,d/f)
        run(["patch","--silent","-p1","-i",previous/"cache/source.patch"],d/"cache/joined",env)
        for family in ("public","cache","retry"):
            w=d/family/"joined"
            for f in l.rglob("*"):
                if f.is_file():
                    t=w/f.relative_to(l);t.parent.mkdir(exist_ok=True,parents=True);os.link(f,t)
            shutil.copyfile(previous/family/"bindings.json.gz",d/family/"previous.json.gz")
            shutil.copyfile(here/family/"bindings.json.gz",d/family/"bindings.json.gz")
        script=(previous/"provider-rebuild.py").read_text()
        script=checked(script,"here=Path(__file__).resolve().parent","here=Path("+repr(str(previous))+")")
        script=checked(script,"assert main==load(here/'main.json.gz')","assert main==load(Path("+repr(str(here)) + ")/'main.gz')")
        script=checked(script,"ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94",product)
        script=checked(script,"load(here/'provider/bindings.json.gz')","load(Path("+repr(str(here)) + ")/'provider/bindings.json.gz')")
        if args.check_inputs:
            separator="mods=set(main)|set(table)"
            script=checked(script,separator,"expected=load(Path("+repr(str(here))+")/'provider/bindings.json.gz')\nfor m,row in expected.items():assert readsha(w/rel(m))==row['source'],m\nraise SystemExit(0)\n"+separator)
        (d/"provider.py").write_text(script)
        q=d/"provider"
        if args.check_inputs:
            for family in ("public","cache","retry"):
                for m,r in load(here/family/"bindings.json.gz").items():
                    assert digest(d/family/"joined"/Path(*m.split(".")).with_suffix(".lean"))==r["source"],(family,m)
            run([sys.executable,d/"provider.py",repo,sdk,l,here/"main.gz",q],d,env)
            print("Verified 146 Main source/facet sets, PathRoleRequest and all four reconstructed source graphs.")
            return
        run([sys.executable,d/"build.py"],d,env)
        b=json.load(open(d/"build-result.json"));assert not b["blocked"] and not b["failed"],b
        run([sys.executable,d/"audit.py"],d,env)
        for family in ("public","retry","cache"):
            assert load(d/family/"final.json.gz")==load(here/family/"bindings.json.gz")
        run([sys.executable,d/"focus.py",repo,d,sdk],d,env)
        assert json.load(open(d/"decisions.json"))==json.load(open(previous/"cache/decisions.json"))
        q=d/"retry"
        with tarfile.open(q/"inputs.tar.gz") as a:a.extractall(q,filter="data")
        shutil.copyfile(q/"PublicationCases.lean",q/"joined/PublicationCases.lean")
        result=run([sdk/"lean","-DwarningAsError=true","-o","PublicationCases.olean","PublicationCases.lean"],q/"joined",env|{"LEAN_PATH":str(q/"joined")})
        assert result==(previous/"retry/retry-controls.log").read_bytes()
        for n,h in json.load(open(q/"results.json"))["outputs"].items():assert digest(q/("normal-"+n))==h
        w=d/"public/joined";publicenv=env|{"LEAN_PATH":str(w)}
        run([sdk/"lean","-DwarningAsError=true","-o","CacheDefault.olean","CacheDefault.lean"],w,publicenv)
        run([sdk/"leanchecker","CacheDefault"],w,publicenv)
        q=d/"provider"
        run([sys.executable,d/"provider.py",repo,sdk,l,here/"main.gz",q],d,env)
        assert run([sys.executable,proot/"controls.py",repo,sdk,q],d,env)==(previous/"provider/provider-controls.log").read_bytes()
        if args.native:
            print(run([sys.executable,proot/"controls.py",repo,sdk,q,args.native.resolve()],d,env).decode(),end="")
        w=q/"work";pe=env|{"LEAN_PATH":str(w)};shutil.copyfile(previous/"OriginalDSO.lean",w/"OriginalDSO.lean")
        run([sdk/"lean","-DwarningAsError=true","-o","OriginalDSO.olean","OriginalDSO.lean"],w,pe)
        run([sdk/"leanchecker","OriginalDSO"],w,pe)
        (d/"anchor").write_bytes(gzip.decompress(git("lean/tests/fixtures/add-needed-anchor.elf.gz")))
        for f in ["Counter.lean","Publisher.lean"]:run([sdk/"lean",previous/f],d,env|{"LEAN_PATH":str(l)})
        run(["sha256sum","-c",previous/"publication.sha256"],d,env)
        inputs=["second"]+["provider/pathless/"+f.name for f in sorted((q/"pathless").glob("*.src"))]
        assert run([sdk/"lean",previous/"CursorControls.lean"],d,pe|{"PROVIDER_CASES":" ".join(inputs)})==(previous/"cursor-controls.log").read_bytes()
        print("Verified four public proof families, original qualifiers, ordinary output hashes, and historical cursor exclusions.")
if __name__=="__main__":main()
