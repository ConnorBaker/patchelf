"""Reconstruct the qualified parser, actual project and matched proof callers without a native build."""
from pathlib import Path
import argparse
import gzip
import json
import os
import runpy
import shutil
import struct
import subprocess
import tempfile

from Candidate import generate
from verify_imports import original,observe
from measure import affected, closure, facets, record, sha

here=Path(__file__).resolve().parent
q=argparse.ArgumentParser(description=__doc__)
q.add_argument("sdk", type=Path)
q.add_argument("prefix", type=Path)
q.add_argument("--variant",choices=["explicit","marked","api"],default="api")
q.add_argument("--trace-receipt",type=Path,help="retain the module and facet manifest for fresh compiler opens")
args=q.parse_args()
sdk,prefix=args.sdk.resolve(),args.prefix.resolve()
prior=here.parent
choice=prior.parent
ordinary=next(x for x in here.parents if x.name=="ordinary")
repo=next(x for x in here.parents if (x/"research/current-plan.json").is_file())
restored=choice/"contract-domain/stored-restore"
ledger=choice/"native-3785b44c4/main.json.gz"
known=json.loads((here/"results.json").read_text())
assert sha(ledger)==known["normal"]
base=json.loads(gzip.decompress(ledger.read_bytes()))
normal=base["modules"]
original(base,prefix,sdk)
expected_bindings=json.loads(gzip.decompress((here/(args.variant+".json.gz")).read_bytes()))["bindings"]
all_bindings=normal|expected_bindings
traced={}
for n in closure(normal,["Patchelf.CLI.Flags"]):
    f=prefix.joinpath(*n.split("."))
    for ext,expected in {".lean":normal[n]["sourceSHA"],**normal[n]["facets"]}.items():
        assert sha(f.with_suffix(ext))==expected,(n,ext)

def marked(text):
    i=text.index("def inspect ");j=text.index("def checked ",i)
    return text[:i]+(here/"marked-inspect.lean.txt").read_text().replace("def markedInspect","def inspect")+"\n"+text[j:]

with tempfile.TemporaryDirectory(prefix="qualified-path-chooser-") as tmp:
    w=Path(tmp);model=w/"model";product=w/"product";up=w/"validation";fixture=w/"test"
    for folder in [model,product,up,fixture]:folder.mkdir()
    env=os.environ|{"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def run(paths,cwd,*cmd,**kwargs):
        return subprocess.run(cmd,cwd=cwd,env=env|{"LEAN_PATH":os.pathsep.join(map(str,paths))},check=True,**kwargs)
    def compile(mod,paths,cwd,trace=False):
        f=Path(*mod.split(".")); prefix_cmd=[]
        if trace:
            traceprefix=w/"compiler-opens"
            prefix_cmd=["strace","-qq","-ff","-e","openat","-o",traceprefix]
        run(paths,cwd,*prefix_cmd,sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f.with_suffix(".lean"))
        if trace: traced[mod]=observe(traceprefix,cwd,paths,mod,all_bindings)
    for n in ["PublicationProjection","SharedCheck","CheckedChoice","Compact","Equivalent","Certified","Observed","ChoiceLaws",
              "Stored","Policy","GateLaws","Attach","Shorter","ShorterLaws"]:
        src=(ordinary/"publication/PublicationProjection.lean" if n=="PublicationProjection" else
             prior/(n+".lean") if n in ["SharedCheck","CheckedChoice","Compact","Equivalent"] else
             here/"../../../../publication-consumers/checked-inspection/Attach.lean" if n=="Attach" else here/(n+".lean"))
        if n=="Shorter":
            s=marked((here/"Certified.lean").read_text()).replace("namespace Certified","namespace Shorter").replace("end Certified","end Shorter")
            b=(here/"Stored.lean").read_text().split("namespace Certified",1)[1].split("end Certified")[0]
            s=(s.replace("public import Patchelf.Elf.MappedPathSet","public import Patchelf.CLI.Flags")
                .replace("open Patchelf Patchelf.Elf ClassView MappedPathSet","open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet")
                .replace("end Shorter",b+"end Shorter"))
            (model/"Shorter.lean").write_text(s)
        else:shutil.copyfile(src,model/(n+".lean"))
        compile(n,[model,prefix],model)
        if n in known["models"]:
            assert sha(model/(n+".lean"))==known["model_source"][n] and sha(model/(n+".olean"))==known["models"][n],n
    for n in ["Observed","ChoiceLaws","Policy","GateLaws","ShorterLaws"]:
        run([model,prefix],model,sdk/"leanchecker",n)
    run([model,prefix],model,sdk/"lean",here/"ModelAudit.lean")
    ref=w/"reference";ref.mkdir();shutil.copyfile(here/"Stored.lean",ref/"Stored.lean")
    source=(here/"Certified.lean").read_text()
    (ref/"Certified.lean").write_text(marked(source) if args.variant!="explicit" else source)
    patch=generate(prefix,product,ref,preserve_names=args.variant=="api")
    expected_patch=here/"lower.patch" if args.variant=="api" else here/"comparison"/(args.variant+".patch")
    assert patch==expected_patch.read_text()
    changed=affected(normal);done=set(normal)-changed
    for n in done:
        f=Path(*n.split("."));(product/f).parent.mkdir(parents=True,exist_ok=True)
        for ext in [".lean",*facets]:
            a=(prefix/f).with_suffix(ext)
            if a.is_file(): os.link(a,(product/f).with_suffix(ext)) if os.stat(a).st_dev==os.stat(product).st_dev else shutil.copyfile(a,(product/f).with_suffix(ext))
    def gitfile(f):
        return subprocess.check_output(["git","show",base["source"]+":"+f],cwd=repo)
    (w/"version").write_bytes(gitfile("version"))
    while changed-done:
        n=next(n for n in sorted(changed-done) if set(normal[n]["direct"])<=done)
        f=Path(*n.split(".")).with_suffix(".lean");dest=product/f;dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists():dest.write_bytes((prefix/f).read_bytes() if (prefix/f).exists() else gitfile("lean/"+str(f)))
        compile(n,[product],product,trace=args.variant=="api");done.add(n)
    runpy.run_path(str(restored/"replay.py"))["stage"](up)
    subprocess.run(["patch","-s","-p1","-i",here/"clients"/(args.variant+".patch")],cwd=up,check=True)
    for n in ["StoredEvidence","StoredPolicy","PublicationProjection","DataRoles","TrailerTransport","RestoreStored",
              "StoredOriginal","StoredFile","CleanupSource","GrowingLayout","SourceLayout","FirstCandidate"]:
        compile(n,[up,product],up,trace=args.variant=="api")
    if args.variant=="api":
        # Fetch the exact detached tree into disposable objects, using only the existing repository for its prerequisite.
        bare=w/"candidate.git"
        subprocess.run(["git","init","--bare","--quiet",bare],check=True)
        common=Path(subprocess.check_output(["git","rev-parse","--path-format=absolute","--git-common-dir"],cwd=repo,text=True).strip())
        git_env=env|{"GIT_ALTERNATE_OBJECT_DIRECTORIES":str(common/"objects")}
        subprocess.run(["git","fetch","--quiet",here/"candidate.bundle","refs/patchelf-research/checked-choice-"+known["candidate"]],cwd=bare,env=git_env,check=True)
        def git(*args):
            return subprocess.check_output(["git",*args],cwd=bare,env=git_env)
        commit=known["candidate"]
        assert git("rev-parse","FETCH_HEAD").decode().strip()==commit
        assert git("rev-parse",commit+"^").decode().strip()==known["parent"]
        assert git("rev-parse",commit+"^{tree}").decode().strip()==known["candidate_tree"]
        assert git("show",commit+":version")==(w/"version").read_bytes()
        for n in normal:
            if n.startswith("Patchelf."):
                f=Path(*n.split(".")).with_suffix(".lean")
                assert git("show",commit+":lean/"+str(f))==(product/f).read_bytes(),n
    result=record(sdk,product,up,base)
    assert result==json.loads(gzip.decompress((here/(args.variant+".json.gz")).read_bytes()))
    for n in ["StoredEvidence","StoredPolicy","StoredFile","StoredOriginal","FirstCandidate"]:
        run([up,product],up,sdk/"leanchecker",n)
    run([up,product],up,sdk/"lean",here/"ClientAudit.lean")
    controls=runpy.run_path(str(choice.parent/"replay.py"))
    stock=gzip.decompress((ordinary/"coverage/pool-one-write/native-69805713e/fixtures/zstd.gz").read_bytes())
    src=controls["with_os"](controls["zero_comment"](stock),43,1)
    dup=gzip.decompress((ordinary/"coverage/pool-one-write/native-69805713e/fixtures/dup.gz").read_bytes())
    bad=bytearray(src);sh=struct.unpack_from("<Q",src,40)[0];width,n=struct.unpack_from("<HH",src,58)
    i=next(i for i in range(n) if struct.unpack_from("<I",src,sh+i*width+4)[0]==6);struct.pack_into("<I",bad,sh+i*width+40,n+1)
    for n,b in {"src":src,"trailer":src+b"recheck-trailer","bad":bad,"dup":dup}.items():(fixture/n).write_bytes(b)
    files=json.loads((prior/"results.json").read_text())["files"]
    assert sha(fixture/"src")==files["src43"]
    for lo in [prefix,product]:
        for a,b,expected in [("src","$ORIGIN/../lib","published43"),("trailer","$ORIGIN/","trailer")]:
            run([lo],fixture,sdk/"lean","-DwarningAsError=true","--run",here/"comparison/Recover.lean",a,b,"result")
            assert sha(fixture/"result")==files[expected]
        run([lo],fixture,sdk/"lean","-DwarningAsError=true","--run",here/"comparison/Refusals.lean","src","bad","dup")
    run([up,product],fixture,sdk/"lean","-DwarningAsError=true","--run",up/"StoredCase.lean","src","decision","$ORIGIN/../lib")
    assert sha(fixture/"decision")==sha(fixture/"decision.normal")==files["published43"]
    if args.variant=="api":
        owned=run([up,product],up,sdk/"lean","-DwarningAsError=true",here/"Owned.lean",capture_output=True,text=True).stdout
        assert owned==(here/"owned.log").read_text()
        run([product],up,sdk/"lean","-DwarningAsError=true",here/"Names.lean")
        if args.trace_receipt:
            args.trace_receipt.write_bytes(gzip.compress(json.dumps(traced,sort_keys=True).encode(),mtime=0))
        archived=here/"compiler-opens.json.gz"
        if archived.is_file(): assert traced==json.loads(gzip.decompress(archived.read_bytes()))
    print(result["cost"])
