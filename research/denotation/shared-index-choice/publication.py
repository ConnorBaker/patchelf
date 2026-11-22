"""Recover the published Path and NEEDED client sources, rebind them on both product tiers."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parents[1]
SHARED=next(RESEARCH.rglob("normal-native-fabc99469/retained-bootstrap/bindings.json.gz")).parents[2]
OLD=next(RESEARCH.rglob("common-indices/ChoiceProof.lean"))
SDK=Path(sys.argv[1]).resolve()
BEFORE,AFTER=map(lambda s:Path(s).resolve(),sys.argv[2:4])
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def compile_proofs(work):
    geom=SHARED.parent.parent
    model=runpy.run_path(str(geom/"replay.py"))
    names=work/"sources"
    model["make"](names)
    def patch(path):sp.run(["patch","-sp1","-i",path],cwd=names,check=True)
    patch(geom.parent/"direct-field-meaning/terminal-acquisition/terminal.patch")
    for n in ("RecordRows","RecordScan"):shutil.copyfile(geom/(n+".lean"),names/(n+".lean"))
    patch(geom/"reader.patch")
    runpy.run_path(str(SHARED.parent/"replay.py"))["extend"](names)
    patch(SHARED/"shared.patch")
    graph=json.load(gzip.open(SHARED/"bindings.json.gz"))["joined"]
    source={k:v for k,v in graph.items() if not k.startswith(("Patchelf.","Cli."))}
    assert len(source)==74
    for k,v in source.items():assert sha(names/(k+".lean"))==v["source"],k
    previous=None
    answers={}
    delta={"Patchelf.Elf.PathIndexAssignments"}
    while (ext:=delta|{k for k,v in graph.items() if delta.intersection(v["direct"])})!=delta:delta=ext
    assert len(delta.intersection(source))==47
    for title,tier in (("before",BEFORE),("after",AFTER)):
        upper=work/title;upper.mkdir()
        current=dict(source)
        current["ChoiceProof"]={"direct":["Patchelf.CLI.Flags"]}
        changed=set(current) if previous is None else (set(source)&delta)|{"ChoiceProof"}
        env=os.environ|{"LEAN_PATH":str(upper)+os.pathsep+str(tier),"PATH":str(SDK)+os.pathsep+os.environ["PATH"]}
        for k in current:
            f=upper/(k+".lean")
            shutil.copyfile((names/(k+".lean")) if k!="ChoiceProof" else (OLD if previous is None else HERE/"ChoiceProof.lean"),f)
            if k not in changed:
                for ext in source[k]["facets"]:
                    os.link((previous/(k+ext)),upper/(k+ext))
        def cc(n):
            sp.run([SDK/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",n+".olean",n+".lean"],env=env,cwd=upper,check=True)
        todo=set(changed)
        with concurrent.futures.ThreadPoolExecutor(4) as threads:
            while todo:
                layer=sorted(k for k in todo if not todo.intersection(current[k]["direct"]))
                assert layer
                list(threads.map(cc,layer));todo.difference_update(layer)
        (upper/"Matched.lean").write_text("import Patchelf.Main\nimport FileResult\nimport ChoiceProof\n")
        sp.run([SDK/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","Matched.lean"],cwd=upper,env=env,check=True)
        rows={}
        for k,v in current.items():
            deps=sp.check_output([SDK/"lean","--deps",k+".lean"],env=env,cwd=upper,text=True).splitlines()
            actual=sorted({'.'.join(Path(x).relative_to(t).with_suffix('').parts) for x in deps for t in (upper,tier) if Path(x).is_relative_to(t)})
            assert actual==sorted(v["direct"]),(k,actual,v["direct"])
            f=upper/(k+".lean")
            rows[k]={"source":sha(f),"olean":sha(f.with_suffix(".olean")),"lines":len(f.read_bytes().splitlines()),"direct":actual}
        for name in ("FileResult","ChoiceProof"):sp.run([SDK/"leanchecker","--fresh",name],env=env,cwd=upper,check=True)
        for k in graph.keys()-source.keys():
            f=tier/(k.replace(".","/")+".lean")
            if k not in delta or previous is None:assert sha(f)==graph[k]["source"],k
            rows[k]={"lines":len(f.read_bytes().splitlines()),"direct":graph[k]["direct"]}
        answers[title]={"modules":len(rows),"edges":sum(len(v["direct"]) for v in rows.values()),"lines":sum(v["lines"] for v in rows.values()),
          "research":{k:rows[k] for k in current}, "rebuilt":sorted(changed)}
        previous=upper
    if (HERE/"public.json.gz").exists():
        assert json.load(gzip.open(HERE/"public.json.gz"))==answers
    return answers

if len(sys.argv)>4:
    work=Path(sys.argv[4]).resolve()
    work.mkdir()
    result=compile_proofs(work)
else:
    with tempfile.TemporaryDirectory(prefix="cross-index-public-") as w:
        result=compile_proofs(Path(w))
print(json.dumps(result,sort_keys=True))
