"""Resolve the case manifest from matching files below one or more fixture roots."""
import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("--cases",type=Path,required=True)
p.add_argument("--root",type=Path,action="append",required=True)
p.add_argument("--paths",type=Path,required=True)
p.add_argument("--manifest",type=Path,required=True)
a=p.parse_args()
cases=json.loads(a.cases.read_text())
wanted={row[k] for row in cases for k in ("source","middle","final") if k in row}
found={}
for root in a.root:
 for path in root.rglob("*"):
  if not path.is_file() or not (0 < path.stat().st_size < 300000): continue
  raw=path.read_bytes()
  if raw[:4]!=b"\x7fELF": continue
  sha=hashlib.sha256(raw).hexdigest()
  if sha in wanted: found.setdefault(sha,str(path.resolve()))
missing=wanted-found.keys()
if missing: raise SystemExit("Missing fixture SHA-256: "+", ".join(sorted(missing)))
for row in cases:
 for k in ("source","middle","final"):
  if k in row: row[k]=found[row[k]]
a.manifest.write_text(json.dumps(cases,indent=2))
a.paths.write_text("\n".join(dict.fromkeys(found.values()))+"\n")
