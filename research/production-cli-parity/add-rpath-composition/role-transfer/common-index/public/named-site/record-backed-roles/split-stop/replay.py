"""Apply the record-backed ADD proof to a split terminal tag/value record."""
import argparse
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent/"replay.py"))
acquisition = base["d"]/"terminal-acquisition"
DENSE = "839702ef84b3b7c06f9164880b58ee013e4820269094ecf5dba618af30e8135a"

def extend(upper):
    dense = next(base["r"].joinpath("research").rglob("loaded-image/dense-fallback/Dense.lean"))
    assert hashlib.sha256(dense.read_bytes()).hexdigest() == DENSE
    shutil.copyfile(dense,upper/"Dense.lean")
    shutil.copyfile(HERE/"RecordBytes.lean",upper/"RecordBytes.lean")
    subprocess.run(["patch","-sp1","-i",HERE/"terminal-reader.patch"],cwd=upper,check=True)

def verify(sdk, parent, work):
    result = base["run"](sdk,parent,work,parent_patch=acquisition/"terminal.patch",
                         parent_binding=acquisition/"bindings.json.gz",extend=extend)
    result["terminalProduct"]=base["sha"]((acquisition/"bindings.json.gz").read_bytes())
    paths = [work/"upper", parent or work/"parent"]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str,paths))}
    row = subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"ActiveSplit.lean",
                                   work/"fixtures/cut184-6"],env=env,text=True).strip()
    assert row == "(11, true, true)"
    result["activeSplit"] = row
    comparison = json.loads((HERE/"comparison.json").read_text())
    encoded = json.dumps(result["cases"],sort_keys=True,separators=(",",":")).encode()
    assert hashlib.sha256(encoded).hexdigest() == comparison["canonicalMatchedCaseSha256"]
    return result

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("sdk",type=Path)
    a.add_argument("--parent",type=Path)
    args=a.parse_args()
    with tempfile.TemporaryDirectory(prefix="add-split-stop-") as tmp:
        result=verify(args.sdk.resolve(),args.parent.resolve() if args.parent else None,Path(tmp))
        assert result==base["gz"](HERE/"verified.json.gz")
        print(result["cost"])
