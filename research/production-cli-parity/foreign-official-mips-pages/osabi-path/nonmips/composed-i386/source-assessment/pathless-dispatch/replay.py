"""Usage: replay.py --repo R --sdk LEAN4 --selected PRODUCT --model MODEL --publication PUB"""
import argparse,gzip,json,os,shutil,subprocess,tempfile
from pathlib import Path
from graph import graph,sha
p=argparse.ArgumentParser()
for arg in ("repo","sdk","selected","model","publication"):
    p.add_argument("--"+arg,type=Path,required=True)
a=p.parse_args()
here=Path(__file__).resolve().parent
tiers=[v.resolve() for v in (a.publication,a.model,a.selected)]
ledger=json.loads(gzip.decompress((here/"RouteCases.json.gz").read_bytes()))
mods=["DispatchNarrow","NarrowNames","PathlessRoute","RouteCases"]
for name,r in ledger.items():
    if name in mods: continue
    f=Path(*name.split("."))
    t=next(d for d in tiers if (d/f.with_suffix(".olean")).is_file())
    for suf,k in ((".lean","source"),(".olean","olean")):
        assert sha(t/f.with_suffix(suf))==r[k],name
os.environ["PATH"]=str(a.sdk.resolve()/"bin")+os.pathsep+os.environ["PATH"]
with tempfile.TemporaryDirectory() as temp:
    w=Path(temp)
    os.environ["LEAN_PATH"]=os.pathsep.join(map(str,[w,*tiers]))
    src=w/"i386.elf"
    src.write_bytes(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]))
    assert sha(src)=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    os.environ["I386_INPUT"]=str(src)
    for m in mods:
        f=m+".lean";shutil.copy2(here/f,w/f)
        out=subprocess.check_output(["lean","-s","131072","-DwarningAsError=true","-o",m+".olean",f],cwd=w,text=True)
    assert out==(here/"cases.log").read_text()
    assert graph(["RouteCases"])==ledger
    subprocess.run(["leanchecker","PathlessRoute"],cwd=w,check=True)
    print(f"Verified {len(ledger)} modules and all original controls")
