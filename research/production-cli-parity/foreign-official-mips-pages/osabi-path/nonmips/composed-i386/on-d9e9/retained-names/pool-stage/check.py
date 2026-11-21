"""Compare a whole mapped-pool admission policy with real source and prior outputs."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
def main():
    ap=argparse.ArgumentParser()
    for key in ["lean","before","trial"]:
        ap.add_argument("--"+key, type=Path, required=True)
    ap.add_argument("--record",action="store_true")
    a=ap.parse_args()
    before,trial,lean = a.before.resolve(),a.trial.resolve(),a.lean.resolve()
    sys.path.insert(0,str(HERE.parent.parent)); from cases import run,operations,sources,sections
    spec=importlib.util.spec_from_file_location("users",HERE.parent/"pool-users/generate.py")
    users=importlib.util.module_from_spec(spec);spec.loader.exec_module(users)
    receipt={}
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        (w/"Driver.lean").write_text("import Patchelf.Main\n")
        sources(w)
        orig=(w/"i386").read_bytes()
        for kind in ("weak","indexed","aux","file","unused"):
            bs=users.case(orig,kind);(w/kind).write_bytes(bs)
            for abi, expected in [("linux","different"),("sysv","equal")]:
                argv=["--set-os-abi",abi,"--force-rpath","--set-rpath",".6"]
                row={}
                for label,lib in [("dba",before),("pool",trial)]:
                    code,stdout,stderr,out=run(lean,lib,w,argv,kind)
                    row[label]=dict(status=code,stdout=stdout,stderr=stderr,out=out)
                    assert code==int(abi=="linux" and label=="pool"), (kind,abi,label,stderr)
                    if code: assert out["sentinel"] and stderr=="patchelf: OS ABI changes an i386 mapped string pool\n"
                command=[lean,"--run",HERE/"Called.lean",kind,"3" if abi=="linux" else "0",expected]
                checked=subprocess.check_output(command,cwd=w,env=dict(os.environ,LEAN_PATH=str(trial)),text=True)
                row["mapped-pool-diff"]=checked.strip()
                receipt[kind+"/"+abi]=row
        gold=json.loads((HERE.parent.parent.parent/"results.json").read_bytes())["guarded"]
        sout,serr=sections(gold["stdout"]),sections(gold["stderr"])
        for key,argv,src in operations():
            code,printed,error,out=run(lean,trial,w,argv,src)
            assert (printed+f"STATUS {code}\n",error,out)==(sout[key],serr[key],gold["outputs"][key])
    dest=HERE/"comparison.json"
    if a.record: dest.write_text(json.dumps(receipt,indent=2)+"\n")
    else: assert json.loads(dest.read_bytes())==receipt
    print("20 grouped commands, 10 source/staged pool comparisons and 13 historical i386 cases passed.")

if __name__=="__main__":main()
