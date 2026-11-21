"""Recheck the i386 outer proof against an exact 8cc direct-import donor. No native build."""
import argparse,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--donor',type=Path,required=True);p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'));a=p.parse_args()
here=Path(__file__).resolve().parent;sdk=a.sdk.resolve();D=a.donor.resolve()
def sha(b):return hashlib.sha256(b).hexdigest()
g=json.loads(gzip.decompress((here/'joint.json.gz').read_bytes()));old=json.loads(gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','ba62ee530f3973cd30cd66d1c310efe0b6f6a9fd:research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9/selected.json.gz'])))
with tempfile.TemporaryDirectory(dir=a.tmp_parent,prefix='i386-command-replay-') as tmp:
 T=Path(tmp);env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(T)+':'+str(D),I386_CASES=str(T))
 def run(*argv):
  q=subprocess.run(argv,cwd=T,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  if q.returncode: raise RuntimeError((argv[-1],q.stdout))
  return q.stdout
 run(os.sys.executable,here/'materialize.py',a.repo)
 for s in here.glob('*.lean'):(T/s.name).write_bytes(s.read_bytes())
 done={}
 def build(n):
  if n in done:return
  r=g[n]
  for dep in r['direct']:build(dep)
  rel=Path(*n.split('.')).with_suffix('.lean'); donor=n in old; s=(D if donor else T)/rel
  assert sha(s.read_bytes())==r['source'],n
  resolved={}
  for ln in run(sdk/'bin/lean','--deps',s).splitlines():
   f=Path(ln)
   if f.is_relative_to(sdk):continue
   root=next(k for k in [T,D] if f.is_relative_to(k))
   k='.'.join(f.relative_to(root).with_suffix('').parts);resolved[k]=sha(f.read_bytes())
  assert resolved==r['direct'],n
  if donor:
   assert r['artifact']==old[n]['artifact'],n
   for ext,digest in old[n].get('facets',{}).items():assert sha(s.with_suffix(ext).read_bytes())==digest,(n,ext)
  else:
   out=run(sdk/'bin/lean','-s','131072','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
   assert 'sorryAx' not in out,n
  assert sha(s.with_suffix('.olean').read_bytes())==r['artifact'],n
  done[n]=True
 for n in ['I386Process','PathlessAppend']:build(n);run(sdk/'bin/leanchecker',n)
 source=subprocess.check_output(['git','-C',a.repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
 assert sha(source)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
 (T/'input.elf').write_bytes(source)
 assert run(sdk/'bin/lean','-DwarningAsError=true',T/'ProcessCases.lean')==(here/'cases.log').read_text()
 print(len(done),'exact compiled closures; two kernels, 16 grouped main calls and six direct checker controls passed')
