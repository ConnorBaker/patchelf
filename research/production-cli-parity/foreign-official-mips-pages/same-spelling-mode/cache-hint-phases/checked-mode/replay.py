"""Rebind the complete comparison over a verified f400 proof prefix. No native link."""
import argparse,hashlib,json,gzip,pathlib as pl,os,subprocess,tempfile
p=argparse.ArgumentParser()
for n in ['repo','base','sdk']:p.add_argument('--'+n,type=pl.Path,required=True)
p.add_argument('--keep',type=pl.Path);a=p.parse_args()
q=pl.Path(__file__).resolve().parent
original=json.load(gzip.open(q/'original.json.gz'));chosen=json.load(gzip.open(q/'ledger.json.gz')); bl=json.loads((q/'research-routes.json').read_text())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
baseline=a.base.resolve();tmp=tempfile.TemporaryDirectory() if not a.keep else None;d=pl.Path(tmp.name if tmp else a.keep.resolve())
src=d/'src';lib=d/'lib';lib.mkdir(exist_ok=False,parents=True);src.mkdir()
def rel(n):return pl.Path(*n.split('.'))
def check(n,root,rec):
 for suffix,h in rec['facets'].items():assert sha(root/(str(rel(n))+suffix))==h,(n,suffix)
for n,rec in original.items():
 check(n,baseline/'lib',rec)
 assert sha(baseline/'src'/rel(n).with_suffix('.lean'))==rec['source'],n
 for dep,h in rec['direct'].items():assert original[dep]['facets']['.olean']==h
 if n in ['Patchelf.CLI.Flags','Patchelf.Main']:continue
 for suffix in rec['facets']:
  f=pl.Path(str(rel(n))+suffix);(lib/f).parent.mkdir(exist_ok=True,parents=True);(lib/f).symlink_to(baseline/'lib'/f)
sourced=set();env={**os.environ,'LEAN_PATH':str(lib),'PATH':str(a.sdk.resolve())+':'+os.environ['PATH']}
def git(*args):return subprocess.check_output(['git','-C',a.repo.resolve(),*args])
(d/'version').write_bytes(git('show','f400bea0:version'))
def build(n):
 if n in sourced:return
 rec=chosen[n]
 for dep,h in rec['direct'].items():
  build(dep);assert sha(lib/rel(dep).with_suffix('.olean'))==h,(n,dep)
 if n not in original or n in ['Patchelf.Main','Patchelf.CLI.Flags']:
  f=src/rel(n).with_suffix('.lean');f.parent.mkdir(exist_ok=True,parents=True)
  if n in original:
   f.write_bytes(git('show','f400bea0:lean/'+str(f.relative_to(src))))
   if n.endswith('Flags'):subprocess.run(['patch','--silent',str(f),str(q/'f400.patch')],check=True)
  elif n in bl:f.write_bytes(git('cat-file','blob',bl[n]['blob']))
  else:f.write_bytes((q/f.name).read_bytes())
  assert sha(f)==rec['source'],n
  o=lib/rel(n).with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True)
  subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',o,f.relative_to(src)],cwd=src,env=env,check=True)
  check(n,lib,rec)
  actual={}
  for fdep in subprocess.check_output([a.sdk/'lean','--deps',f.relative_to(src)],cwd=src,env=env,text=True).splitlines():
   dep=pl.Path(fdep)
   if dep.is_relative_to(lib):actual['.'.join(dep.relative_to(lib).with_suffix('').parts)]=sha(dep)
  assert actual==rec['direct'],n
 sourced.add(n)
for n in ['Patchelf.Main','SourceOffer']:build(n)
for n in ['SourceOffer','PublicationBound','NamedMode']:subprocess.run([a.sdk/'leanchecker',n],env=env,check=True)
print(len(sourced),'bound nodes;',len(original),'verified original project nodes')
