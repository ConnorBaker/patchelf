"""Compile the source-reverse of the field change on an explicitly pinned parent."""
import argparse
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

def sha(data):
    return hashlib.sha256(data).hexdigest()

p=argparse.ArgumentParser()
for name in ('repo','sdk','donor','ledger','overlay','pin','report'):
    p.add_argument('--'+name,required=True,type=Path if name!='pin' else str)
a=p.parse_args()
base=json.load(gzip.open(a.ledger))
if 'modules' in base: base=base['modules']
graph={n:list(v['imports']) for n,v in base.items()}
root=a.overlay.resolve()
rows={}
for n in TopologicalSorter(graph).static_order():
    r=base[n]
    dest=Path(*n.split('.'));stem=root/dest; donor=a.donor/dest
    file=stem.with_suffix('.lean')
    if n.startswith('Patchelf.'):
        src=subprocess.check_output(['git','-C',a.repo,'show',a.pin+':lean/'+str(dest)+'.lean'])
    else:
        src=None
    changed=(src is not None and sha(src)!=r['source']) or any(rows[k]['fresh'] for k in graph[n])
    stem.parent.mkdir(parents=True,exist_ok=True)
    if changed:
        file.write_bytes(src)
        for suffix in ('.olean','.olean.private','.olean.server','.ir'):
            f=stem.with_suffix(suffix)
            if f.is_symlink(): f.unlink()
        subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',str(stem.with_suffix('.olean').relative_to(root)),str(file.relative_to(root))],cwd=root,env=dict(os.environ,LEAN_PATH=str(root)),check=True)
    else:
        assert sha(donor.with_suffix('.olean').read_bytes())==r['olean'],n
        for suffix in ('.olean','.olean.private','.olean.server','.ir'):
            f=stem.with_suffix(suffix)
            if not f.exists():f.symlink_to(donor.with_suffix(suffix))
    rows[n]={'fresh':changed,'source':sha(src) if src is not None else r['source'],'physical':len(src.splitlines()) if src is not None else r['physical'],'olean':sha(stem.with_suffix('.olean').read_bytes()),'imports':{x:rows[x]['olean'] for x in graph[n]}}
a.report.write_text(json.dumps(rows,indent=2)+'\n')
