"""Recompile six source leaves using the exact registered product and proof tiers."""
import argparse, gzip, json, os, shutil, subprocess, tempfile
from pathlib import Path
from graph import graph, sha

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--sdk", type=Path, required=True)
    p.add_argument("tiers", type=Path, nargs="+", help="ordered source plus compiled module roots")
    a=p.parse_args()
    srcroot=Path(__file__).resolve().parent
    tiers=[t.resolve() for t in a.tiers]
    modules=["EmptySet","SamePool","EmptyHeader","EmptyPublic","SetterCases","PublicCases"]
    roots=["EmptySet","EmptyPublic","SetterCases","PublicCases"]
    ledgers={m:json.loads(gzip.decompress((srcroot/(m+".json.gz")).read_bytes())) for m in roots}
    for ledger in ledgers.values():
        for name,row in ledger.items():
            if name in modules: continue
            f=Path(*name.split("."))
            t=next(t for t in tiers if (t/f.with_suffix(".olean")).is_file())
            assert all(sha(t/f.with_suffix(ext))==row[key] for ext,key in [(".olean","olean"),(".lean","source")]),name
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp)
        os.environ["PATH"]=str(a.sdk.resolve()/"bin")+os.pathsep+os.environ["PATH"]
        os.environ["LEAN_PATH"]=os.pathsep.join(map(str,[w,*tiers]))
        src=w/"i386";one=w/"one";out=w/"out"
        src.write_bytes(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]))
        assert sha(src)=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
        subprocess.run(["python3",srcroot/"single-null.py",src,one],check=True)
        os.environ.update(I386_INPUT=str(src),I386_ONE=str(one),I386_DEST=str(out))
        for m in modules:
            f=m+".lean";shutil.copyfile(srcroot/f,w/f)
            log=subprocess.check_output(["lean","-s","131072","-DwarningAsError=true","-o",m+".olean",f],cwd=w,text=True)
            if m in ("SetterCases","PublicCases"):
                assert log==(srcroot/({"SetterCases":"setter","PublicCases":"cases"}[m]+".log")).read_text(),m
        for m in roots: assert graph([m])==ledgers[m],m
        for m in ["EmptySet","EmptyPublic"]: subprocess.run(["leanchecker",m],cwd=w,check=True)
        print("Six fresh modules, two kernels, eight setter controls and sixteen literal writes passed.")
if __name__=="__main__": main()
