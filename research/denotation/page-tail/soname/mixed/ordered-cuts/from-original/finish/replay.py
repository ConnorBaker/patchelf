"""Rebuild the 92d source-proof comparison using an authenticated normal compiler prefix."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORDERED = HERE.parent.parent
M = runpy.run_path(str(HERE/"materialize.py"))
B = runpy.run_path(str(HERE/"bindings.py"))
OBS = runpy.run_path(str(HERE/"observations.py"))
SOURCE = "92d3438f49baacc790ba956b413263961a70aa20"
NORMAL = ORDERED/"normal-native-92d3438f4/main.json.gz"
EXPECTED = json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))

def replay(sdk, native):
    native = native.resolve()
    sdk = sdk.resolve()
    assert B["digest"](sdk/"lean")==EXPECTED["sdk"]
    assert B["digest"](NORMAL)=="7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982"
    normal = json.loads(gzip.decompress(NORMAL.read_bytes()))["modules"]
    graph = EXPECTED["modules"]
    with tempfile.TemporaryDirectory(prefix="elf-cut-finish-") as t:
        work=Path(t)
        up,lib=work/"upper",work/"lib"
        lib.mkdir()
        M["materialize"](up)
        for src in (*HERE.parent.glob("*.lean"),*(ORDERED/"cut-read").glob("*.lean")):
            if src.stem in graph:
                shutil.copyfile(src,up/src.name)
        narrow=(up/"SupportedFinish.lean").read_text()
        baseline=narrow.replace("import SymbolSupport","import CleanupWords").replace("Symbols.retained out","out.owners")
        (up/"CutFinish.lean").write_text(baseline)
        env=os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[up,lib])), "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
        def run(command,cwd=up):
            return subprocess.check_output(command,cwd=cwd,env=env,text=True)
        built=set()
        def build(name):
            if name in built:return
            row=graph[name]
            rel=Path(*name.split(".")).with_suffix(".lean")
            for dep in row["direct"]:build(dep)
            product=name.startswith(("Patchelf.","Cli."))
            base=lib if product else up
            dest=base/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            if name in normal:
                origin=native/rel
                for suffix in (".lean",*row["facets"]):
                    path=origin.with_suffix(suffix)
                    assert B["digest"](path)==(row["source"] if suffix==".lean" else row["facets"][suffix]),(name,suffix)
                    # Independent name for every borrowed file so the donor can be released immediately.
                    if path.stat().st_dev==base.stat().st_dev:os.link(path,dest.with_suffix(suffix))
                    else:shutil.copyfile(path,dest.with_suffix(suffix))
            else:
                if product:
                    dest.write_bytes(subprocess.check_output(["git","-C",M["REPO"],"show",SOURCE+":lean/"+str(rel)]))
                assert B["digest"](dest)==row["source"],name
                run([sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel],base)
                for suffix,sha in row["facets"].items():assert B["digest"](dest.with_suffix(suffix))==sha,(name,suffix)
            built.add(name)
        for n in graph:build(n)
        assert B["inventory"](sdk,[up,lib],normal)==EXPECTED
        audit=(up/"AuditTemplate").read_text()
        lines=[]
        for n in ["SupportedFinish","CutFinish"]:
            run([sdk/"leanchecker",n])
            test=up/("Audit"+n+".lean")
            test.write_text(audit.replace("import WinnerCase","import Registered\nimport CleanupWords\nimport "+n))
            lines.append(run([sdk/"lean","-DwarningAsError=true",test.name]))
        assert "".join(lines)==(HERE/"audit.txt").read_text()
        assert OBS["observe"](sdk,env)==json.loads((HERE/"cases.json").read_text())
        print("Both strict kernels, actual project bindings, standard-axiom audits, and all four normal CLI cases passed.")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sdk",type=Path,required=True,help="verified Lean 4.29.1 bin directory")
    ap.add_argument("--lib",type=Path,required=True,help="flat source and compiler facets from normal-native-92d3438f4")
    a=ap.parse_args()
    replay(a.sdk,a.lib)
