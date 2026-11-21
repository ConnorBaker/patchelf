from pathlib import Path
import os,sys,json,hashlib,subprocess,concurrent.futures
k=Path(sys.argv[1]);sys.path.insert(0,str(k));from report import report
from makecase import extra,manifest
d=Path.cwd();work=d/'grid/area';extra(work);base=work/'cases/6ffffefc.linked';gold=json.load(open(k/'partial/cases.json'))['trial']
for n,diff in json.load(open(k/'partial/inputs.json')).items():
 s=bytearray(base.read_bytes())
 for i,v in diff:s[i]=v
 (work/'cases'/n).write_bytes(s)
sdk=Path(os.environ['LEAN_SDK_BIN'])
def run(pair):
 name,tag=pair;t=f'{name}{tag}';manifest(work,t)
 cmd=work/(t+'.tsv')
 if tag==22:
  rows=[]
  for key,r in gold.items():
   dst=work/(t+'-outs')/key;dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
   rows.append('\t'.join([key,*r['args'],str(dst),str(work/'cases'/r['source'])]))
  cmd.write_text('\n'.join(rows)+'\n')
 env={**os.environ,'LEAN_PATH':str(d/name),'PROVIDER_CASES':str(cmd)}
 for lab,args in [('grid',[k/'Batch.lean']),('observe',['--run',k/'Observe.lean',cmd])]:
  with (work/(lab+'-'+t+'.log')).open('w') as f:subprocess.run([sdk/'lean',*args],cwd=work,env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
 return t,report(work,t)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:allrows=dict(ex.map(run,[(e,n) for e in ['base','next']for n in [51,22]]))
(d/'matrices.json').write_text(json.dumps(allrows,sort_keys=True,indent=2)+'\n')
for n in [51,22]:
 old=allrows['base'+str(n)];new=allrows['next'+str(n)]
 print(n,len(new),'same',sum(r==new[k]for k,r in old.items()),'changed',[k for k in old if new[k]!=old[k]])
