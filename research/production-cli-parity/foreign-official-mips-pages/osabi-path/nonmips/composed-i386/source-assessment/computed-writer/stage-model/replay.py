"""Replay the small observer join and two continuation cuts on the shared computed writer."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here=Path(__file__).resolve().parent

def digest(src):
    return hashlib.sha256(src.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser()
    for name in ("repo","sdk","prepared","product"):
        parser.add_argument("--"+name,required=True,type=Path)
    args=parser.parse_args()
    repo,sdk,prepared,product=(p.resolve() for p in (args.repo,args.sdk,args.prepared,args.product))
    bindings=json.loads((here/"bindings.json").read_text())
    assert digest(sdk/"lean")==bindings["compiler"]
    for name,facets in bindings["inputs"].items():
        base=(product if name.startswith("Patchelf.") else prepared)/name.replace(".","/")
        for ext,h in facets.items():
            assert digest(Path(str(base)+ext))==h,(name,ext)
    with tempfile.TemporaryDirectory(prefix="stage-wp-") as tmp:
        w=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(w,prepared,product))),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        for mod in ("StageModel","WPCut","SelectCont"):
            shutil.copyfile(here/(mod+".lean"),w/(mod+".lean"))
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],cwd=w,env=env,check=True)
            subprocess.run([sdk/"leanchecker",mod],cwd=w,env=env,check=True)
        shutil.copyfile(here/"Cases.lean",w/"Cases.lean")
        original=subprocess.check_output(["git","-C",repo,"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
        assert hashlib.sha256(original).hexdigest()=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
        source=bytearray(original)
        for abi in (0,3):
            source[7]=abi
            (w/"source").write_bytes(source)
            trace=subprocess.check_output([sdk/"lean","--run","Cases.lean","source"],cwd=w,env=env,text=True)
            assert trace==(here/"cases.log").read_text()
            for tag in (15,29):
                out=w/("source."+str(tag))
                assert out.read_bytes()[7]==abi
                if abi==3:
                    expected={15:"c90d0bbb3d85c95c5e26328109872a954f3d65aaa289ea9a18d1e260559ff787",
                              29:"729a1f08296ef9ae6f1f48b9b115dbc6641b622affc85848f27353cce131d466"}
                    assert digest(out)==expected[tag]
                print(abi,tag,digest(out))
            print(trace,end="")
if __name__=="__main__":
    main()
