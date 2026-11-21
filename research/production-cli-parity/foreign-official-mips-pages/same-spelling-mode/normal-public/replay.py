#!/usr/bin/env python3
"""Source-bound proof replay; omit --product to compile the entire source cone."""
import argparse, gzip, hashlib, json, os, pathlib, posixpath, shutil, subprocess, tempfile
ap=argparse.ArgumentParser()
ap.add_argument('--sdk-bin',required=True,type=pathlib.Path)
ap.add_argument('--product',type=pathlib.Path,help='optional bound src/lib tier, otherwise compile from source')
ap.add_argument('--tmp-parent',type=pathlib.Path,default=pathlib.Path('/dev/shm'))
a=ap.parse_args();here=pathlib.Path(__file__).resolve().parent
repo=pathlib.Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
sdk=a.sdk_bin.resolve(); version=subprocess.check_output([sdk/'lean','--version'],text=True)
assert '4.29.1' in version and 'f72c35b3f637c8c6571d353742168ab66cc22c00' in version,version
rev='38f532438ccdf52009fee3ab7a90dfb57005fb0d'
base='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/'
vp=base+'virtual-readback/version-guards/';rp=base+'virtual-readback/retained-roles/'
product='f400bea0a4eff246562695bfc26b4ea419da0b17'
def git(r,p):return subprocess.check_output(['git','-C',repo,'show',r+':'+posixpath.normpath(p)])
def sha(b):return hashlib.sha256(b).hexdigest()
def load(p):return json.loads(gzip.decompress(git(rev,p)))
nodes=json.loads(gzip.decompress((here/'public-bindings.json.gz').read_bytes()))['nodes']
old='a59fbd9ce2b44d4e7eab2f8eb22f681a32559151'
oldbase='research/production-cli-parity/foreign-official-mips-pages/'
oldrefs={
 'NarrowStored':oldbase+'residual-consumers/backing-insertion/source-geometry/field-image/public-realization/selected-meaning/stored-reader/NarrowStored.lean',
 'Trace':'research/production-cli-parity/foreign-soname/fresh-allocation-closure/reader-sharing/joined-5df/generic-role-projection/joined-9796/original-path/source/Trace.lean',
 'Origin':'research/production-cli-parity/foreign-soname/fresh-allocation-closure/reader-sharing/joined-5df/generic-role-projection/joined-9796/original-path/source/Origin.lean'}
with tempfile.TemporaryDirectory(prefix='mode-public-replay-',dir=a.tmp_parent) as tmp:
 w=pathlib.Path(tmp); src=w/'src'; lib=w/'lib'; vs=w/'version-sources'
 for d in [src,lib,vs]:d.mkdir()
 refs=load(vp+'sources.json.gz')
 for n,r in refs.items():
  if 'commit' in r:b=git(r['commit'],r['path'])
  elif 'gzip' in r:b=gzip.decompress(git(rev,vp+r['gzip']))
  else:b=git(rev,vp+r['file'])
  (vs/(n+'.lean')).write_bytes(b)
 subprocess.run(['patch','-s','-p1'],cwd=vs,input=gzip.decompress(git(rev,vp+'derived.patch.gz')),check=True)
 for n,patch in json.loads(git(rev,vp+'resolved/overrides.json'))['resolved'].items():
  (vs/(n+'.lean')).write_bytes(git(rev,vp+'resolved/source/'+n+'.lean'))
  if patch:subprocess.run(['patch','-s','-p1'],cwd=vs,input=gzip.decompress(git(rev,vp+'resolved/'+patch)),check=True)
 roles=json.loads(git(rev,rp+'source-refs.json'))
 for n,r in nodes.items():
  rel=pathlib.Path(*n.split('.')).with_suffix('.lean');dest=src/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  own=here/'source'/rel
  if own.exists():b=own.read_bytes()
  elif n in oldrefs:b=git(old,oldrefs[n])
  elif (vs/rel).exists():b=(vs/rel).read_bytes()
  elif n in roles:
   q=roles[n];b=git(q.get('commit',rev),q['path'] if 'commit' in q else rp+q['path'])
  elif n.startswith('Cli.'):b=gzip.decompress((here/'vendor'/(n+'.lean.gz')).read_bytes())
  else:b=git(product,'lean/'+rel.as_posix())
  assert sha(b)==r['source'],('source',n,sha(b),r['source']);dest.write_bytes(b)
 (w/'version').write_bytes(git(product,'version'))
 env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib))
 done=set();facets={}
 def build(n):
  if n in done:return
  r=nodes[n]
  for dep in r['direct']:build(dep)
  rel=pathlib.Path(*n.split('.'));s=src/rel.with_suffix('.lean');o=lib/rel.with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
  isproduct=n.startswith(('Patchelf.','Cli.'))
  if a.product and isproduct:
   p=a.product.resolve();ps=p/('src' if (p/'src').exists() else 'lean')/rel.with_suffix('.lean')
   assert sha(ps.read_bytes())==r['source'],n
   po=p/'lib'/rel.with_suffix('.olean');assert sha(po.read_bytes())==r['artifact'],('product artifact',n)
   for f in po.parent.glob(po.stem+'.*'):
    if f.name.endswith(('.olean','.olean.private','.olean.server','.ir')):os.link(f,o.parent/f.name)
  else:
   q=subprocess.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',o,s],cwd=src,env=env,capture_output=True,text=True)
   if q.returncode:raise RuntimeError(n+'\n'+q.stdout+q.stderr)
   if n=='PublicFile':
    assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in q.stdout,q.stdout
  deps=subprocess.check_output([sdk/'lean','--deps',s],env=env,text=True).splitlines()
  direct={'.'.join(pathlib.Path(f).relative_to(lib).with_suffix('').parts) for f in deps if pathlib.Path(f).is_relative_to(lib)}
  assert direct==set(r['direct']),('imports',n,direct,set(r['direct']))
  facets[n]=sha(o.read_bytes());done.add(n)
 build('PublicFile')
 subprocess.run([sdk/'leanchecker','PublicFile'],cwd=src,env=env,check=True)
 inputs=w/'inputs';inputs.mkdir()
 for n in ['fixtures.py','provider-prepared.gz','inputs.json']:(w/n).write_bytes(git('8d7683ef2f9375d7602b9f435108fb4ffeab51ae',base+n))
 subprocess.run(['python3',w/'fixtures.py',repo,inputs],check=True,capture_output=True)
 shared={};exec(git('8d7683ef2f9375d7602b9f435108fb4ffeab51ae',base+'replay.py').decode().split('def main(t):')[0],shared)
 fixture=inputs/'fixtures';special=inputs/'special';fixture.mkdir();special.mkdir()
 for f in list(inputs.iterdir()):
  if f.is_file():shutil.move(f,fixture/f.name)
 for name in ['split-order','two-active','watch-high','watch-low']:(special/name).write_bytes(shared['prepare']((fixture/'free.elf').read_bytes(),name))
 outputs=w/'outputs';outputs.mkdir()
 driver=(here/'verification/FinalCases.lean').read_text().replace('"../inputs"',json.dumps(str(inputs))).replace('"../outputs"',json.dumps(str(outputs)))
 (src/'FinalCases.lean').write_text(driver)
 run=subprocess.run([sdk/'lean','--root',src,src/'FinalCases.lean'],cwd=src,env=env,text=True,capture_output=True,check=True)
 assert run.stdout==(here/'verification/FinalCases.log').read_text(),run.stdout
 actual={p.name:sha(p.read_bytes())for p in outputs.iterdir()}
 assert actual==json.loads((here/'verification/output-hashes.json').read_text()),actual
 print(json.dumps({'root':'PublicFile','sources':len(done),'physical':sum(r['physical']for r in nodes.values()),'edges':sum(len(r['direct'])for r in nodes.values()),'matching_recorded_public_facets':sum(facets[n]==nodes[n]['artifact']for n in done),'kernel':'PASS','literal_outputs':len(actual),'source_cases':16,'product_reused':bool(a.product)},sort_keys=True))
