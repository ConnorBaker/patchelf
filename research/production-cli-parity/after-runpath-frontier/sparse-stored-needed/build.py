"""Cold-build the historical CLI plus the source-qualified sparse CLI in one source-bound environment."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

a=argparse.ArgumentParser(description=__doc__)
for k in ("lean","out","repo"):
    a.add_argument("--"+k,type=Path,required=True)
args=a.parse_args()
here=Path(__file__).resolve().parent
dense=here.parent/"useful-stored-needed"
known=json.loads((dense/"build.json").read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=here.parent/"needed-substitution"
with tempfile.TemporaryDirectory(prefix="needed sparse sources ") as tmp:
    root=Path(tmp)
    (root/old.name).symlink_to(old,target_is_directory=True)
    stage=root/dense.name
    stage.mkdir()
    for file in dense.glob("*.lean"):
        assert sha(file)==known["modules"][file.stem]["source_sha256"],file
        if file.name=="NeededWords.lean":
            shutil.copyfile(here/file.name,stage/file.name)
        else:
            (stage/file.name).symlink_to(file)
    shutil.copyfile(dense/"build.py",stage/"build.py")
    subprocess.run([sys.executable,stage/"build.py","--lean",args.lean.resolve(),"--out",args.out.resolve(),
                    "--repo",args.repo.resolve()],check=True)
actual=json.loads((args.out/"successor-build.json").read_text())
assert known["actual_successor_closure"]==actual["actual_successor_closure"]
assert {n for n,r in actual["modules"].items() if r["source_sha256"]!=known["modules"][n]["source_sha256"]}=={"NeededWords"}
print(args.out/"successor-build.json")
