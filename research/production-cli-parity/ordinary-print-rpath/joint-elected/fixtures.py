"""Reconstruct the checked ELF controls, optionally from another copy of the pinned package executable."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--apt',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
a=p.parse_args();spec=json.loads((Path(__file__).resolve().parent/'evidence'/'inputs.json').read_text())
src=a.apt.read_bytes();digest=lambda b:hashlib.sha256(b).hexdigest()
if digest(src)!=spec['package_source']:raise SystemExit('source executable hash differs')
a.out.mkdir()
for label,item in spec['cases'].items():
 data=bytearray(src)
 for i,raw in item['writes']:
  value=bytes.fromhex(raw);data[i:i+len(value)]=value
 assert digest(data)==item['sha256'],label
 dest=a.out/label;dest.mkdir();(dest/'in').write_bytes(data)
