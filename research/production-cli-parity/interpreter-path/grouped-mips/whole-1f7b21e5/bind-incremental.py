"""Bind compiled project imports and object inputs of a clean, linked native build."""
import argparse,gzip,hashlib,json,os,re,shlex,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['stage','repo','sdk']:p.add_argument(k,type=Path)
p.add_argument('revision')
a=p.parse_args();d=a.stage.resolve();top=d/'product';project=top/'lean';lake=project/'.lake'
def git(*args):return subprocess.check_output(['git','-C',a.repo,*args])
def hashb(b):return hashlib.sha256(b).hexdigest()
def sha(f):
 with f.open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
meta={}
for f in git('ls-tree','-r','--name-only',a.revision,'lean','version').decode().splitlines():
 h=sha(top/f);assert h==hashb(git('show',a.revision+':'+f)),f;meta[f]=h
cli=lake/'packages/Cli';cli_rev=subprocess.check_output(['git','-C',cli,'rev-parse','HEAD']).decode().strip()
assert cli_rev=='7802da01beb530bf051ab657443f9cd9bc3e1a29'
assert not subprocess.check_output(['git','-C',cli,'status','--porcelain','--untracked-files=no'])
setups={};arts={};count=0
for f in sorted(lake.rglob('*.setup.json')):
 x=json.loads(f.read_bytes()); name=x['name'];assert name not in setups,name
 dest={}
 for mod,points in x['importArts'].items():
  dest[mod]=[]
  for pt in points:
   q=Path(pt);assert q.resolve().is_relative_to(lake) and q.is_file()
   key=str(q.relative_to(project))
   if key not in arts:arts[key]=sha(q)
   count+=1;dest[mod].append(key)
 setups[name]=dict(sha=sha(f),imports=dest)
b=lake/'build/bin/patchelf'
trace=json.loads(b.with_suffix('.trace').read_bytes());log=trace['log'][0]['message']
cmd=log.split('.> ',1)[1];objs={}
for token in shlex.split(cmd):
 if token.endswith(('.o','.o.export','.a')):
  f=Path(token); f=f if f.is_absolute() else project/f
  assert f.exists(),f
  assert f.resolve().is_relative_to(lake) or f.resolve().is_relative_to(a.sdk.resolve()),f
  objs[token]=sha(f)
assert len(objs)>=105 and 'Patchelf.Main' in setups
assert (d/'native.log').read_text().rstrip().endswith('Build completed successfully (233 jobs).')
o=dict(source=a.revision,parent=git('rev-parse',a.revision+'^').decode().strip(),native=sha(b),size=b.stat().st_size,
 cli=cli_rev,sdk=subprocess.check_output([a.sdk/'bin/lean','--version']).decode().strip(),sources=meta,setupCount=len(setups),bindingsCount=count,
 setups=setups,artifacts=arts,objectCount=len(objs),objects=objs,command=cmd,
 nativeBuild='Single b53bb498 source and object tier patched only at the two elected units; complete recorded reverse forcibly rebuilt, retained original inputs SHA-checked; normal lake build 233/233',incremental=json.loads((d/'inc-inputs.json').read_bytes()))

old=json.loads(gzip.decompress((d/'packet/bindings.json.gz').read_bytes()));fresh=set(o['incremental']['reverse'])
assert o['native']!=old['native']
keep={name for name in o['setups'] if name not in fresh};assert len(keep)+len(fresh)==len(old['setups'])
assert all(old['setups'][name]==o['setups'][name] for name in keep)
retained={}
for key,val in o['artifacts'].items():
 if key not in old['artifacts'] or key.replace('.lake/build/lib/lean/','').split('.')[0].replace('/','.') in fresh:continue
 retained[key]=(old['artifacts'][key]==val)
assert all(retained.values())
o['sourceIdenticalModules']=sorted(keep)
o['identicalRetainedImportArtifacts']=len(retained)
for path,digest in old['objects'].items():
 if '/.lake/build/ir/' in path and path.split('/.lake/build/ir/',1)[1].split('.')[0].replace('/','.') in fresh:continue
 assert objs[path]==digest,path

(d/'bindings.json.gz').write_bytes(gzip.compress((json.dumps(o,indent=2,sort_keys=True)+'\n').encode(),mtime=0))
print(o['source'],o['native'],len(meta),len(setups),count,len(arts),len(objs))
