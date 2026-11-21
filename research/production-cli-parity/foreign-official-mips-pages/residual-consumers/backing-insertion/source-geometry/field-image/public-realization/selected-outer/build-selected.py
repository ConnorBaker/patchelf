import argparse,concurrent.futures as F,gzip,hashlib,json,os,subprocess as sp
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--base',type=Path,required=True);ap.add_argument('--sdk-bin',type=Path,required=True);args=ap.parse_args()
w=Path(__file__).resolve().parent;repo=args.repo.resolve();base=args.base.resolve();sdk=args.sdk_bin.resolve();rev='9c1ae41a';old='67896975a' 
def git(*a):return sp.check_output(['git','-C',str(repo),*a])
H=lambda b:hashlib.sha256(b).hexdigest()
roster=json.loads(git('show','cea25e97d:research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/bindings.json'))
r={n:{**x,'imports':{k:roster[k]['baseArtifact'] for k in x['imports']if k.startswith('Patchelf.')}}for n,x in roster.items()if n.startswith('Patchelf.')};closure={}
def deps(n):
 if n not in closure:closure[n]={n}.union(*(deps(k)for k in r[n]['imports']if k.startswith('Patchelf.')))
 return closure[n]
nodes=deps('Patchelf.Elf.ClassPathSlot');sources={};changed=set();lib=w/'lib';src=w/'src';lib.mkdir(exist_ok=True);src.mkdir(exist_ok=True)
for n in sorted(nodes):
 p=n.replace('.','/');oldsrc=git('show',old+':lean/'+p+'.lean');b=git('show',rev+':lean/'+p+'.lean');sources[n]=b
 a=base/(p+'.olean');assert H(a.read_bytes())==r[n]['baseArtifact'],n
 if n not in ['Patchelf.Elf.ClassPlacement','Patchelf.Elf.ClassPathSlot']:assert H(oldsrc)==r[n]['source'],n
 for k,h in r[n]['imports'].items():
  if k.startswith('Patchelf.'):assert h==r[k]['baseArtifact'],(n,k)
 if b!=oldsrc:changed.add(n)
 s=src/(p+'.lean');s.parent.mkdir(parents=True,exist_ok=True);s.write_bytes(b)
affected={n for n in nodes if deps(n)&changed};print('verified',len(nodes),'donors; fresh reverse',len(affected),sorted(affected),flush=True)
for n in nodes-affected:
 p=n.replace('.','/');(lib/p).parent.mkdir(parents=True,exist_ok=True)
 for e in ['.olean','.olean.private','.olean.server','.ir']:
  a=base/(p+e)
  if a.exists():os.link(a,lib/(p+e))
env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib))
def build(n):
 p=n.replace('.','/');(lib/p).parent.mkdir(parents=True,exist_ok=True)
 with (w/(n+'.log')).open('w')as f:sp.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',lib/(p+'.olean'),src/(p+'.lean')],env=env,stdout=f,stderr=sp.STDOUT,check=True)
 print('fresh',n,flush=True)
with F.ThreadPoolExecutor(max_workers=3)as ex:
 done=nodes-affected;pending=set(affected);running={}
 while pending or running:
  for n in sorted(pending.copy()):
   if set(k for k in r[n]['imports']if k.startswith('Patchelf.'))<=done:running[ex.submit(build,n)]=n;pending.remove(n)
  for f in F.wait(running,return_when=F.FIRST_COMPLETED)[0]:done.add(running.pop(f));f.result()
records={}
for n in sorted(nodes):
 p=n.replace('.','/');s=src/(p+'.lean');a=lib/(p+'.olean')
 actual=[Path(x)for x in sp.check_output([sdk/'lean','--deps',s],env=env,text=True).splitlines()if '/Patchelf/'in x]
 expected=[lib/(k.replace('.','/')+'.olean')for k in r[n]['imports']if k.startswith('Patchelf.')];assert sorted(map(str,actual))==sorted(map(str,expected)),(n,actual,expected)
 records[n]={'sourceSHA256':H(s.read_bytes()),'artifactSHA256':H(a.read_bytes()),'physical':len(s.read_bytes().splitlines()),'imports':{k:H((lib/(k.replace('.','/')+'.olean')).read_bytes())for k in r[n]['imports']if k.startswith('Patchelf.')}}
(w/'bindings.json.gz').write_bytes(gzip.compress(json.dumps({'selected':git('rev-parse',rev).decode().strip(),'parent':old,'fresh':sorted(affected),'modules':records},sort_keys=True).encode(),mtime=0));print('BOUND',len(records),'physical',sum(x['physical']for x in records.values()),flush=True)
