"""Combine compiler-selected closures, checking source, object and direct-edge agreement at every shared module."""
import argparse,functools,gzip,hashlib,json
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for key in ('public','path','out'):
    ap.add_argument('--'+key,type=Path,required=True)
a=ap.parse_args()
rd=lambda f:json.loads(gzip.decompress(f.read_bytes()))['nodes']
n=rd(a.public);path=rd(a.path)
def reach(nodes,root):
    seen=set()
    def visit(m):
        if m not in seen:
            seen.add(m)
            for k in nodes[m]['deps']:visit(k)
    visit(root)
    return seen
path_root=reach(path,'PathSequenceRecords')
common=sorted(path_root&n.keys())
for m in common:assert n[m]==path[m],m
extra=sorted(path_root-n.keys())
n.update({m:path[m] for m in extra})
totals={}
for k in ['Cli','production','research']:
    used=[v for v in n.values() if v['owner']==k]
    totals[k]=[len(used),sum(r['physical'] for r in used),sum(r['nonblank'] for r in used)]
pairs=sum(len(reach(n,m))-1 for m in n)
a.out.write_text(json.dumps(dict(path_root='PathSequenceRecords',public_inventory_sha256=hashlib.sha256(a.public.read_bytes()).hexdigest(),path_inventory_sha256=hashlib.sha256(a.path.read_bytes()).hexdigest(),matched=common,additional=extra,combined_totals=totals,combined_transitive_bindings=pairs),indent=2)+'\n')
