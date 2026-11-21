"""Check the bounded ablation on a source-matched Preparation prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
for key in ("old-sdk","new-sdk","research","product","fixture","stage-cases"):
    p.add_argument("--"+key,type=Path,required=True)
a = p.parse_args()
c,w = a.research.resolve(),a.product.resolve()
sources = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
results = json.loads((here/"results.json").read_bytes())
def digest(data):
    return hashlib.sha256(data).hexdigest()
def run(sdk,args,paths,cwd):
    env = dict(os.environ,PATH=str(sdk.resolve()/"bin")+os.pathsep+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str,paths)))
    return subprocess.check_output(args,cwd=cwd,env=env,text=True)
with tempfile.TemporaryDirectory() as tmp:
    t = Path(tmp)
    for name,r in sources.items():
        src = next(x/(name+".lean") for x in [c,w] if (x/(name+".lean")).exists())
        assert digest(src.read_bytes()) == r["source"] and digest(src.with_suffix(".olean").read_bytes()) == r["olean"]
        bound = [Path(x) for x in run(a.old_sdk,["lean","--deps",src],[c,w],t).splitlines()]
        direct = {str(x.relative_to(y).with_suffix("")):digest(x.read_bytes())
                  for x in bound for y in (c,w) if x.is_relative_to(y)}
        assert direct == r["direct"],name
    geo=(c/"GeometrySource.lean").read_text()
    prep=(c/"Preparation.lean").read_text()
    i,j,k=geo.index("private instance"),geo.index("def getRead"),geo.index("\ndef demand")
    derive="deriving instance DecidableEq for Format, Span\n"
    fallback="def getRead (r : Except String α) : Except String {v // r=.ok v} :=\n  MonadAttach.attach (m := ExceptT String Id) r\n"
    private="".join(f"private instance : DecidableEq {typ} := fun a b => by cases a; cases b; simp only [{typ}.mk.injEq]; infer_instance\n" for typ in ("Format","Span"))
    test=a.stage_cases.read_text().replace('/dev/shm/i386-prefix-integration/source.elf',str(a.fixture.resolve()))
    assert digest(a.fixture.read_bytes())=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    for variant,source in {"old":geo,"derived":geo[:i]+derive+fallback+geo[k:],"full":geo[:i]+derive+geo[j:],
                           "private":geo[:i]+private+fallback+geo[k:]}.items():
        d=t/variant; d.mkdir()
        for mod,txt in [("GeometrySource",source),("Preparation",prep)]:
            (d/(mod+".lean")).write_text(txt)
            run(a.old_sdk,["lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],[d,c,w],d)
            assert digest((d/(mod+".olean")).read_bytes())==results[variant][mod+".olean"][1]
        run(a.old_sdk,["leanchecker","Preparation"],[d,c,w],d)
        (d/"StageCases.lean").write_text(test)
        checks=run(a.old_sdk,["lean","--run","StageCases.lean"],[d,c,w],d)
        assert checks==(here/"cases.log").read_text()
    cmp=(here/"Equations.template").read_text()
    for start,end,token,old,new in [("def Model.enroll","structure Geometry","ENROLL","Model.enroll","Model.enrollTrial"),
                                    ("def Model.geometry","end I386Image","GEOMETRY","Model.geometry","Model.geometryTrial"),
                                    ("def Source.prepare","end PoolAppend","PREPARE","Source.prepare","Source.prepareTrial")]:
        source=prep if token=="PREPARE" else geo
        body=source[source.index(start):source.index(end,source.index(start))]
        cmp=cmp.replace("{{"+token+"}}",body.replace(old,new).replace("← getRead","← captured"))
    (t/"Compare.lean").write_text(cmp)
    run(a.old_sdk,["lean","-DwarningAsError=true","-o","Compare.olean","Compare.lean"],[c,w],t)
    run(a.old_sdk,["leanchecker","Compare"],[t,c,w],t)
    (t/"Concrete.lean").write_bytes((here/"Concrete.lean").read_bytes())
    run(a.new_sdk,["lean","-DwarningAsError=true","-o","Concrete.olean","Concrete.lean"],[],t)
    run(a.new_sdk,["leanchecker","Concrete"],[t],t)
    print("33 parent modules, 43 imports, four source variants, seven controls, three caller equations and the concrete SDK law passed.")
