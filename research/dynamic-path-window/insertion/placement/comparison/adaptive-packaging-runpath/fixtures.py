"""Reconstruct the genuine source-only version-name alias from pinned apt bytes."""
import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--apt',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();d=json.loads((Path(__file__).parent/'fixtures.json').read_text());raw=a.apt.read_bytes();assert hashlib.sha256(raw).hexdigest()==d['apt_sha256'];b=bytearray(raw)
for off,old,new in d['patches']:
 old,new=bytes.fromhex(old),bytes.fromhex(new);assert b[off:off+len(old)]==old;assert len(old)==len(new);b[off:off+len(new)]=new
assert hashlib.sha256(b).hexdigest()==d['alias_sha256'];a.out.mkdir(parents=True,exist_ok=False);(a.out/'apt').write_bytes(raw);(a.out/'glibc-alias').write_bytes(b);print(json.dumps({'apt':d['apt_sha256'],'glibc-alias':d['alias_sha256']}))
