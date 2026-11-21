"""Recompile only research declarations on a digest-verified 912 normal product."""
from pathlib import Path
import argparse,gzip,hashlib,io,json,os,subprocess,tarfile,tempfile,shutil
P=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def load(f):return json.loads(gzip.decompress(f.read_bytes()))
ap=argparse.ArgumentParser()
ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--lower',required=True,type=Path)
ap.add_argument('--sdk',required=True,type=Path,help='Lean 4.29.1 bin directory')
a=ap.parse_args();parents=load(P/'main.gz');final=load(P/'joint.gz')
sourceMap=json.loads((P/'sources.json').read_bytes());git=lambda pin,name:subprocess.check_output(['git','show',pin+':'+name],cwd=a.repo)
with tempfile.TemporaryDirectory(prefix='dep-public-912-')as tmp:
 t=Path(tmp);w=t/'work';w.mkdir()
 env=dict(os.environ,LEAN_PATH=str(w),PATH=str(a.sdk.resolve())+':'+os.environ['PATH'])
 def run(cmd,cwd=w):return subprocess.run(cmd,cwd=cwd,env=env,check=True,capture_output=True,text=True).stdout
 seen=set(parents);archives={}
 for n,r in parents.items():
  k=Path(n.replace('.','/'))
  for ext,h in {'.lean':r['source'],**r['facets']}.items():
   f=(a.lower/k).with_suffix(ext);o=(w/k).with_suffix(ext);o.parent.mkdir(parents=True,exist_ok=True)
   assert sha(f.read_bytes())==h,(n,ext)
   try:os.link(f.resolve(),o)
   except OSError:shutil.copyfile(f,o)
 def staged(n):
  where=sourceMap[n]
  if 'file'in where:return (P/where['file']).read_bytes()
  if 'member' not in where:return git(where['pin'],where['path'])
  key=where['pin'],where['path']
  if key not in archives:archives[key]=tarfile.open(fileobj=io.BytesIO(git(*key)),mode='r:gz')
  return archives[key].extractfile(where['member']).read()
 def build(n):
  if n in seen:return
  r=final[n]
  for k in r['direct']:build(k)
  src=staged(n);assert sha(src)==r['source'],n
  (w/(n+'.lean')).write_bytes(src)
  print(run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean']),end='')
  assert sha((w/(n+'.olean')).read_bytes())==r['facets']['.olean'],n
  imported=[Path(x).resolve() for x in run(['lean','--deps',n+'.lean']).splitlines()]
  assert {'.'.join(d.relative_to(w).with_suffix('').parts):sha(d.read_bytes()) for d in imported if d.is_relative_to(w)}==r['direct'],n
  seen.add(n)
 build('BalancedPublication');build('DirectPublication');assert seen==set(final)
 for k in ['BalancedPublication','DirectPublication']:run(['leanchecker',k])
 controls='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/cross-operations/direct-original/inputs.tar.gz'
 common=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2']
 direct=[*common,'equal','different','short','duplicate-source','blocked','marked-cache']
 balanced=[*common,'different','short','blocked','marked-cache']
 with tarfile.open(fileobj=io.BytesIO(git('51db8f365',controls)),mode='r:gz')as ar:
  for n in direct:(t/n).write_bytes(ar.extractfile(n).read())
 for k,files,log in [('DirectCases',direct,'final-direct-cases.log'),('JoinedBalancedCases',balanced,'final-balanced-cases.log')]:
  assert run(['lean','--run',P/(k+'.lean'),*files],cwd=t)==(P/log).read_text()
 actual={f.name:sha(f.read_bytes()) for pattern in ["*.actual","*.remove"] for f in t.glob(pattern)}
 assert actual==json.loads((P/"outputs.json").read_bytes())
 print('Both independent qualified publications and all complete-file comparisons matched.')
