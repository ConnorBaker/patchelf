#!/usr/bin/env python3
"""Four-leaf exact-action replay; no normal/native build."""
from pathlib import Path
import argparse,gzip,json,hashlib,tempfile,shutil,subprocess,os
p=Path(__file__).resolve().parent
a=argparse.ArgumentParser();a.add_argument('--lower',type=Path,required=True);a.add_argument('--sdk',type=Path,required=True);a=a.parse_args()
ledger=json.load(gzip.open(p/'bindings.json.gz'));own=['Compose','NoNull','Tagged','Cases']
def sha(q):return hashlib.sha256(q.read_bytes()).hexdigest()
for n,v in ledger.items():
 if n in own:continue
 q=a.lower/n.replace('.','/')
 assert sha(q.with_suffix('.lean'))==v['source'],n
 for s,h in v['facets'].items():assert sha(q.with_suffix(s))==h,(n,s)
 for k,h in v['direct'].items():assert ledger[k]['facets']['.olean']==h,(n,k)
with tempfile.TemporaryDirectory(prefix='temp-add-action-')as name:
 d=Path(name);env={**os.environ,'LEAN_PATH':f'{d}:{a.lower}','PATH':f'{a.sdk}:'+os.environ.get('PATH','')}
 for n in own:shutil.copy2(p/(n+'.lean'),d/(n+'.lean'))
 for n in own:
  q=d/(n+'.lean');v=ledger[n]
  out=subprocess.run([str(a.sdk/'lean'),'-o',n+'.olean',q.name],cwd=d,env=env,text=True,capture_output=True,check=True)
  if n=='Cases':assert '[true, true, true, true, true, true, true, true, true]'in out.stdout
  assert sha(q)==v['source']
  for s,h in v['facets'].items():assert sha(q.with_suffix(s))==h,(n,s)
  deps=subprocess.check_output([str(a.sdk/'lean'),'--deps',q.name],cwd=d,env=env,text=True)
  actual={}
  for line in deps.splitlines():
   z=Path(line)
   if z.suffix!='.olean':continue
   for base in [d,a.lower]:
    try:r=z.relative_to(base)
    except ValueError:continue
    actual['.'.join(r.with_suffix('').parts)]=sha(z);break
  assert actual==v['direct'],(n,actual,v['direct'])
 subprocess.run([str(a.sdk/'leanchecker'),'Cases'],cwd=d,env=env,check=True)
print('56 source/artifact/import records, four fresh leaves, nine controls and kernel PASS; temporary tier removed')
