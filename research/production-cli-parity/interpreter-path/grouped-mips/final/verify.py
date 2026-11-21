import hashlib,gzip,json,os,subprocess,sys
from pathlib import Path
w=Path(sys.argv[1]).resolve();sdk=Path(os.environ['SDK']);repo=sys.argv[2];original=json.loads(gzip.decompress((w/'original.gz').read_bytes()))['records'];records={};changed=['Patchelf.CLI.Flags','Patchelf.Main']
for n,p in original.items():
 rel=Path(*n.split('.'));o=(w/'lib'/rel).with_suffix('.olean');f='lean/'+rel.with_suffix('.lean').as_posix()
 new=dict(p)
 if n.startswith('Patchelf'):
  b=subprocess.check_output(['git','-C',repo,'show','b53bb498:'+f])
  new.update(source=hashlib.sha256(b).hexdigest(),physical=len(b.splitlines()),nonblank=sum(bool(t.strip()) for t in b.splitlines()))
 for k,path in [('olean',o),('ir',o.with_suffix('.ir'))]:new[k]=hashlib.sha256(path.read_bytes()).hexdigest()
 if n not in changed:assert all(new[k]==p[k] for k in ['source','olean','ir','physical','nonblank']),n
 else:
  source=w/'src'/rel.with_suffix('.lean')
  dep=subprocess.check_output([sdk/'lean','--deps',source],text=True,env=dict(os.environ,LEAN_PATH=str(w/'lib')))
  found=sorted(Path(x).relative_to(w/'lib').with_suffix('').as_posix().replace('/','.') for x in dep.splitlines() if x.startswith(str(w/'lib')+'/'))
  assert found==sorted(p['direct'])
 records[n]=new
for n,x in records.items():
 x['imports']={key:records[key]['olean'] for key in x['imports']}
for n in [k for k in records if k not in changed]:assert records[n]['imports']==original[n]['imports']
def summary(graph):return [len(graph),sum(len(r['direct']) for r in graph.values()),sum(len(r['imports']) for r in graph.values()),sum(r['physical'] for r in graph.values()),sum(r['nonblank'] for r in graph.values())]
print(summary(original),summary(records))
(w/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(dict(donor='51c58ad4',source='b53bb4989a920db21c82aa36e4d485f95e8e8f63',fresh=changed,summary=summary(records),records=records),sort_keys=True).encode(),mtime=0))
