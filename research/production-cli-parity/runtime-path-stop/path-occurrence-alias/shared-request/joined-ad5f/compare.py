import hashlib,json,subprocess,os,sys
from pathlib import Path
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
root=Path(sys.argv[1])
old=root/'b-out';new=root/'c-out'
lines=(root/'b-out.log').read_text().splitlines();assert lines==(root/'c-out.log').read_text().splitlines()
hashes={p.name:digest(p) for p in old.iterdir() if p.is_file()}
assert len(lines)==len(hashes)==160 and all(x.endswith(' OK') for x in lines)
assert hashes=={p.name:digest(p) for p in new.iterdir() if p.is_file()}
guests={}
for f in ['inactive-shared','inactive-disjoint','soname-shared','soname-disjoint']:
 vals=[]
 for output in [old,new]:
  codes=[int(subprocess.check_output([output/(f+'-short-false-'+p)])) for p in ['false','true']]
  assert codes==[73,73 if f.endswith('-shared') else 88];vals.append(codes)
 guests[f]=vals
print(json.dumps(dict(originals={p.name:digest(p) for folder in ['fixtures','pairs'] for p in (root/folder).glob('*') if p.name in {x.split()[0] for x in lines}}, outputs=hashes,guests=guests),sort_keys=True,indent=2))
