"""Replay the ordinary grouped i386 command on its exact normal-module source closure."""
import argparse
import gzip
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from graph import graph, sha
from build_upper import build, order

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--repo",type=Path,required=True)
    arg.add_argument("--sdk",type=Path,required=True)
    arg.add_argument("tiers",nargs="+",type=Path,help="source-matched compiled roots for Qualified and product")
    a=arg.parse_args()
    here=Path(__file__).resolve().parent
    ledger=json.loads(gzip.decompress((here/"command.json.gz").read_bytes()))
    tiers=[p.resolve() for p in a.tiers]
    roots=["GroupedConstruction","GroupedCases"]
    for name,row in ledger.items():
        if name in order+roots:continue
        f=Path(*name.split("."))
        t=next(t for t in tiers if (t/f.with_suffix(".olean")).is_file())
        assert all(sha(t/f.with_suffix(ext))==row[key] for ext,key in [(".lean","source"),(".olean","olean")]),name
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp);src=w/"i386.elf";out=w/"out.elf"
        src.write_bytes(subprocess.check_output(["git","-C",str(a.repo.resolve()),"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]))
        assert sha(src)=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
        os.environ.update(I386_INPUT=str(src),I386_DEST=str(out))
        sources=w/"source";sources.mkdir()
        routes=json.loads((here/"unchanged-routes.json").read_text())
        for name in order+roots:
            f=name+".lean"
            if f in routes:
                rec=routes[f]
                data=subprocess.check_output(["git","-C",str(a.repo.resolve()),"show",rec["rev"]+":"+rec["path"]])
                (sources/f).write_bytes(data)
            else: shutil.copyfile(here/"source"/f,sources/f)
            assert sha(sources/f)==ledger[name]["source"],name
        env=build(a.sdk.resolve(),tiers,sources,w,roots)
        os.environ.update(env)
        assert (w/"GroupedCases.log").read_bytes()==(here/"cases.log").read_bytes()
        assert graph(["GroupedCases"])==ledger
        for name in ("I386Process","GroupedConstruction"):
            subprocess.run(["leanchecker",name],cwd=w,env=env,check=True)
        print("Checked all registered source and compiler artifacts, public theorem and eight literal writes.")
if __name__=="__main__":main()
