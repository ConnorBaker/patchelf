"""Regenerate a committed native source-cost census from caller-specified build inputs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--variant",choices=("979","B"),required=True)
ap.add_argument("--sdk",type=Path,required=True)
ap.add_argument("--sources",type=Path,action="append",required=True,help="source roots to search by exact digest")
ap.add_argument("--lib",type=Path,action="append",required=True,help="actual Lean module lookup order")
a=ap.parse_args()
reference=here/(a.variant+"-native.json.gz")
ledger=json.loads(gzip.decompress(reference.read_bytes()))
catalogue={}
for m,entry in ledger["nodes"].items():
    choices=[root/(m+".lean") for root in a.sources]
    source=next((f for f in choices if f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest()==entry["sha256"]),None)
    if source is None:
        raise ValueError(f"Missing pinned source for {m}")
    catalogue[m]={"file":str(source),"sha256":entry["sha256"],"owner":entry["owner"],
                  "artifact":entry["facets"][".olean"]}
with tempfile.TemporaryDirectory() as d:
    work=Path(d)
    path=work/"inputs.json"
    path.write_text(json.dumps(catalogue))
    out=work/"recomputed.gz"
    cmd=["python3",here/"inventory.py","--sdk",a.sdk,"--catalogue",path,"--out",out]
    for lib in a.lib:
        cmd.extend(["--lib",lib])
    subprocess.run([*cmd,*ledger["roots"]],check=True)
    assert json.loads(gzip.decompress(out.read_bytes()))==ledger
