"""Verify the semantic public API and test its role projections on two actual encodings."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
from graph import graph,sha

p=argparse.ArgumentParser()
for arg in ("sdk","tier","repo","upstream"):p.add_argument("--"+arg,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;tier=a.tier.resolve()
assert sha(a.upstream)=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
old=json.loads(gzip.decompress(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show","dffbf87f8:research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/bindings.json.gz"])))
for name,row in old.items():
    f=tier/Path(*name.split("."))
    assert sha(f.with_suffix(".lean"))==row["source"],name
    assert sha(f.with_suffix(".olean"))==row["artifact"],name
with tempfile.TemporaryDirectory() as temp:
    w=Path(temp)
    env={**os.environ,"PATH":str(a.sdk.resolve()/"bin")+os.pathsep+os.environ["PATH"],
         "LEAN_PATH":str(w)+os.pathsep+str(tier),"I386_PACKAGE_CASES":str(w)}
    src=w/"source.elf"
    src.write_bytes(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]))
    assert sha(src)=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    for file,force in [("upstream.elf",[]),("different-mode.elf",["--force-rpath"])]:
        subprocess.run([a.upstream,"--set-os-abi","Linux",*force,"--set-rpath","$ORIGIN/libs","--output",w/file,src],check=True)
    for name in ["ListPairs","GroupedConstruction","PackageCases"]:
        f=name+".lean";shutil.copy2(here/f,w/f)
        log=subprocess.check_output(["lean","-s","131072","-DwarningAsError=true","-o",name+".olean",f],env=env,cwd=w,text=True)
        if name=="PackageCases": assert log==(here/"cases.log").read_text()
    subprocess.run(["leanchecker","GroupedConstruction"],env=env,cwd=w,check=True)
    assert json.loads(subprocess.check_output(["python3",here/"segments.py"],cwd=w))==json.loads((here/"segments.json").read_text())
    os.environ.update(env)
    for m in ("GroupedConstruction","PackageCases"):
        assert graph([m])==json.loads(gzip.decompress((here/(m+".json.gz")).read_bytes()))
    print("Verified both complete bound graphs, the public kernel, Main and all role/segment controls.")
