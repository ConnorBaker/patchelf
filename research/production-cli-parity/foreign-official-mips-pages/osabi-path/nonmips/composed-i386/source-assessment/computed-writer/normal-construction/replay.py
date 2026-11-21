#!/usr/bin/env python3
"""Replay the compact normal-product i386 source qualifier; never builds native code."""
import argparse,contextlib,gzip,hashlib,json,os,pathlib,subprocess,tarfile,tempfile
p=argparse.ArgumentParser();p.add_argument('--product',required=True,type=pathlib.Path);p.add_argument('--sdk',required=True,type=pathlib.Path);p.add_argument('--output-dir',type=pathlib.Path,help='fresh caller-owned build directory, retained for a public upper replay');a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;product=a.product.resolve();sdk=a.sdk.resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((here/'source-manifest.json').read_text());order=json.loads((here/'order.json').read_text())
rows=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
external=set(order)
for r in rows:
 if r['module'] in external:continue
 stem=product/pathlib.Path(*r['module'].split('.'))
 for suffix,key in [('.lean','sourceSha256'),('.olean','artifactSha256')]:
  path=stem.with_suffix(suffix)
  assert sha(path)==r[key],('normal product binding',path,key)
if a.output_dir:
 a.output_dir=a.output_dir.resolve();a.output_dir.mkdir(parents=True,exist_ok=False)
 scope=contextlib.nullcontext(str(a.output_dir))
else:scope=tempfile.TemporaryDirectory(prefix='i386-qualified-replay-',dir='/dev/shm')
with scope as name:
 d=pathlib.Path(name)
 with tarfile.open(here/'source.tar.gz','r:gz') as t:t.extractall(d,filter='data')
 for n,h in manifest.items():assert sha(d/n)==h,('source',n)
 env={**os.environ,'PATH':str(sdk)+':'+os.environ.get('PATH',''),'LEAN_PATH':str(d)+':'+str(product)}
 for m in order:
  r=subprocess.run([str(sdk/'lean'),'-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=d,env=env,capture_output=True,text=True)
  assert r.returncode==0,(m,r.stdout,r.stderr)
  if m=='Qualified':
   assert 'sorryAx' not in r.stdout and 'axioms: [propext, Classical.choice, Quot.sound]' in r.stdout,r.stdout
 subprocess.run([str(sdk/'leanchecker'),'Qualified'],cwd=d,env=env,check=True)
 fixture=d/'input.elf';fixture.write_bytes(gzip.decompress((here/'input.elf.gz').read_bytes()))
 assert sha(fixture)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
 env.update(I386_SOURCE=str(fixture),I386_OUTPUT=str(d))
 r=subprocess.run([str(sdk/'lean'),'QualifiedCases.lean'],cwd=d,env=env,capture_output=True,text=True)
 assert r.returncode==0,(r.stdout,r.stderr)
 assert r.stdout==(here/'cases.log').read_text(),r.stdout
 print(json.dumps({'productBindings':len(rows)-len(external),'supplementalSources':len(order),'kernelExit':0,'comparisons':16,'emptyRefusal':True,'wholeQualifiedModules':len(rows),'temporaryTree':str(d) if a.output_dir else 'retired on exit'}))
