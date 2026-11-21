"""Check original, strict historical and partial role semantics in the two already-built Main environments."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tarfile,tempfile
from pathlib import Path
k=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for arg in ['old','trial','sdk']:p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args();sdk=a.sdk.resolve()
def verified(prefix,inventory):
 rs=json.load(gzip.open(inventory))
 for n,r in rs.items():
  f=prefix/(n.replace('.','/')+'.lean')
  for ext,h in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():assert hashlib.sha256(f.with_suffix(ext).read_bytes()).hexdigest()==h,(n,ext)
 return prefix
old=verified(a.old.resolve(),k.parent/'selected-bindings.json.gz');trial=verified(a.trial.resolve(),k/'bindings.json.gz')
with tempfile.TemporaryDirectory() as temp:
 d=Path(temp)
 with tarfile.open(k.parent/'fixtures.tar.gz') as ar:base=ar.extractfile('6ffffefc.linked').read()
 for name,diff in json.loads((k/'inputs.json').read_text()).items():
  bs=bytearray(base)
  for i,x in diff:bs[i]=x
  (d/name).write_bytes(bs)
 cases=json.loads((k/'cases.json').read_text())
 assert len(cases['old'])==22 and cases['old'].keys()==cases['trial'].keys()
 assert all((r['args'],r['source'])==(cases['trial'][n]['args'],cases['trial'][n]['source']) for n,r in cases['old'].items())
 for t,prefix in [('old',old),('trial',trial)]:
  (d/(t+'-results')).mkdir()
  rows=[]
  for name,r in cases[t].items():
   dest=d/(t+'-results')/name;dest.write_bytes(b'SENTINEL');dest.chmod(0o640)
   rows.append('\t'.join([name,*r['args'],str(dest),str(d/r['source'])]))
  f=d/(t+'.tsv');f.write_text('\n'.join(rows)+'\n')
  env={**os.environ,'LEAN_PATH':str(prefix),'PROVIDER_CASES':str(f)}
  comparator='Baseline' if t=='old' else 'Historical'
  subprocess.run([sdk/'lean','-DwarningAsError=true','-o',d/(comparator+'.olean'),k/(comparator+'.lean')],cwd=k,env=env,check=True)
  log=subprocess.check_output([sdk/'lean',k.parent/'Batch.lean'],env=env,cwd=d,stderr=subprocess.STDOUT,text=True)
  for name,r in cases[t].items():
   m=log.split('BEGIN '+name+'\n',1)[1].split('END '+name+' ',1);assert m[0].splitlines()==r['diagnostics'] and int(m[1].splitlines()[0])==r['result']
   dst=d/(t+'-results')/name;assert hashlib.sha256(dst.read_bytes()).hexdigest()==r['output'] and oct(dst.stat().st_mode&0o777)==r['mode']
 env={**os.environ,'LEAN_PATH':str(trial)}
 log=subprocess.check_output([sdk/'lean','--run',k/'Display.lean','old.tsv','trial.tsv'],env=env,cwd=d,text=True)
 for line in log.splitlines():
  tab,n,*observation=line.split();assert observation==cases[tab[:-4]][n]['observed']
 assert (k/'bytes.log').read_text()==subprocess.check_output([sdk/'lean','--run',k/'Errors.lean','late-structure','same-tag','nonutf8-fit','trial-results/nonutf8-fit-alias'],cwd=d,env=env,text=True)
 print('22 commands in each environment, raw observations, strict reader laws and file bytes verified.')
