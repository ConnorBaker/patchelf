"""Replay the original-operand derivation at the complete public SourceFile action."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parent.parent/"source-proof"
P=runpy.run_path(str(PUBLIC/"replay.py"))
CHANGED=["WordLanes","WordSource","SourceFile"]
ORDER=[*P["ORDER"]]
ORDER.insert(ORDER.index("WordSource"),"WordLanes")

def install(up):
    shutil.copyfile(HERE/"WordLanes.lean",up/"WordLanes.lean")
    subprocess.run(["patch","-s","-p0","-i",HERE/"source.patch"],cwd=up,check=True)

def receipt(sdk,up,lo):
    fn=P["capture"]
    fn.__globals__["ORDER"]=ORDER
    return fn(sdk,up,lo)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk",type=Path)
    ap.add_argument("--product",type=Path,required=True)
    ap.add_argument("--public",type=Path,help="use an authenticated 996fcfe4b research prefix")
    args=ap.parse_args()
    with TemporaryDirectory(prefix="needed-word-operands-") as tmp:
        root=Path(tmp)
        up,lo=root/"up",root/"lib"
        shutil.copytree(args.product,lo)
        if args.public:
            shutil.copytree(args.public,up)
            build=CHANGED
        else:
            P["materialize"](up)
            P["WIRE"]["extras"](lo)
            build=[*P["EXTRA"],*ORDER]
        install(up)
        env=P["shell"](args.sdk,up,lo)
        for name in build:
            cwd=lo if name in P["EXTRA"] else up
            f=P["PRIOR"]["module"](name)
            subprocess.run([args.sdk/"lean","-j1","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],
                           cwd=cwd,env=env,check=True)
        actual=receipt(args.sdk,up,lo)
        expected=json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
        assert actual==expected
        subprocess.run([args.sdk/"leanchecker","--fresh","SourceFile"],cwd=up,env=env,check=True)
        audit=subprocess.check_output([args.sdk/"lean","-DwarningAsError=true",HERE/"OperandAudit.lean"],
                                     cwd=up,env=env,text=True)
        assert audit.strip()=="176 declarations",audit
        cases=root/"cases"
        cases.mkdir()
        assert P["cases"](args.sdk,up,lo,cases)==json.loads((PUBLIC/"cases.json").read_text())
        split=subprocess.check_output([args.sdk/"lean","--run",HERE/"Split.lean",cases/"watch"],
                                     cwd=up,env=env,text=True)
        assert split.strip()=='split gives same output: Except.error "DYNAMIC operand"',split
        print(actual["costs"])

if __name__=="__main__":
    main()
