"""Bind the proofs-only alternative to the already reconstructed full direct-expression comparison."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import runpy
import subprocess as sp
import sys
import tempfile

here=Path(__file__).resolve().parent
research=here.parents[1]
parent=next(research.rglob("normal-native-fabc99469/retained-bootstrap/bindings.json.gz"))
ledger=json.load(gzip.open(parent.parents[2]/"bindings.json.gz"))["joined"]
old=json.load(gzip.open(parent))["recorded_original_modules"]
sdk,base,proofs=map(lambda arg:Path(arg).resolve(),sys.argv[1:4])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(w):
    (w/"flat").mkdir()
    stage=w/"flat"
    (w/"version").write_bytes(sp.check_output(["git","-C",here,"show","fabc99469:version"]))
    root="Patchelf.Elf.PathIndexAssignments"
    changed={root}
    while (extended:=changed|{k for k,v in ledger.items() if set(v["direct"])&changed})!=changed:changed=extended
    assert len(changed)==66
    todo=set(changed)
    for n,v in ledger.items():
        rel=Path(*n.split("."));p=(stage/rel).with_suffix(".lean");p.parent.mkdir(exist_ok=True,parents=True)
        src=(base if n in old else proofs)/rel.with_suffix(".lean")
        assert sha(src)==v["source"]
        if n==root:shutil.copyfile(src,p)
        else:os.link(src,p)
        if n not in changed:
            for ext in v["facets"]:
                donor=src.with_suffix(ext)
                expected=old[n]["facets"][ext] if n in old else v["facets"][ext]
                assert sha(donor)==expected,(n,ext)
                os.link(donor,p.with_suffix(ext))
    sp.run(["patch","-sp1","-i",here/"proofs-only.patch"],cwd=stage,check=True)
    env=os.environ|{"LEAN_PATH":str(stage),"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def check(n):
        rel=Path(*n.split("."))
        sp.run([sdk/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",rel.with_suffix(".olean"),rel.with_suffix(".lean")],cwd=stage,env=env,check=True)
        if n!=root:
            src=(base if n in old else proofs)/rel.with_suffix(".lean")
            for ext in ledger[n]["facets"]:
                assert sha(src.with_suffix(ext))==sha((stage/rel).with_suffix(ext)),(n,ext)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        while todo:
            now=sorted(n for n in todo if not todo.intersection(ledger[n]["direct"]))
            list(pool.map(check,now));todo.difference_update(now)
    shutil.copyfile(here/"ChoiceProof.lean",stage/"ChoiceProof.lean")
    command=lambda a:sp.run(a,cwd=stage,check=True,env=env)
    command([sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o","ChoiceProof.olean","ChoiceProof.lean"])
    (stage/"Matched.lean").write_text("import Patchelf.Main\nimport FileResult\nimport ChoiceProof\n")
    command([sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","Matched.lean"])
    command([sdk/"leanchecker","--fresh","FileResult"])
    command([sdk/"leanchecker","--fresh","ChoiceProof"])
    matched=runpy.run_path(str(here/"replay.py"))
    files={k:Path(*k.split(".")).with_suffix(".lean") for k in old}
    checked=matched["controls"](sdk,base,stage,w,old,ledger,changed&old.keys(),files,env,direct=False)
    reference=json.load(gzip.open(here/"recommended.json.gz"))
    assert checked["changedFacets"]==reference["changedFacets"]
    assert checked["physical"]==reference["physical"]
    actual={ext:sha((stage/Path(*root.split("."))).with_suffix(ext)) for ext in (".lean",".olean",".olean.private",".olean.server",".ir")}
    assert actual[".ir"]==old[root]["facets"][".ir"]
    print(json.dumps({"recompiled product and publication clients":len(changed),"identical downstream facet sets":len(changed)-1,
        "public pairs":len([v for v in checked["outputs"].values() if isinstance(v,list) and len(v)==5]),"product root":actual,"FileResult":sha(stage/"FileResult.olean"),"ChoiceProof":sha(stage/"ChoiceProof.olean")}))
if len(sys.argv)>4:
    w=Path(sys.argv[4]).resolve();w.mkdir();run(w)
else:
    with tempfile.TemporaryDirectory() as t:run(Path(t))
