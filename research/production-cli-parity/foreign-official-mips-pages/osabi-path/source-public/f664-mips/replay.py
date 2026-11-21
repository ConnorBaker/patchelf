"""Rebind the unchanged source-useful MIPS process statement to exact f664.
Reuses a verified normal f664 product; never builds native or product modules.
"""
import argparse, concurrent.futures, gzip, hashlib, io, json, os, subprocess, tarfile, tempfile
from pathlib import Path
from fixtures import fixtures
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sdk',type=Path,required=True,help='Lean4.29.1 SDK root')
p.add_argument('--lib',type=Path,required=True,help='exact f664 normal library with source and all compiled facets')
p.add_argument('--proof-tier',type=Path,help='optional existing proof tier; verifies all sources/facets instead of rebuilding')
p.add_argument('--report',type=Path)
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
a=p.parse_args(); here=Path(__file__).resolve().parent; sdk=a.sdk.resolve(); product=a.lib.resolve()
load=lambda n:json.loads(gzip.decompress((here/n).read_bytes()))
sha=lambda b:hashlib.sha256(b).hexdigest()
sources=load('sources.json.gz'); expected=load('bindings.json.gz')
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output([sdk/'bin/lean','--version'],text=True)
with tarfile.open(fileobj=io.BytesIO(gzip.decompress((here/'source-overrides.tar.gz').read_bytes()))) as archive:
 overrides={m.name[:-5]:archive.extractfile(m).read() for m in archive.getmembers()}
def source(n):
 r=sources['sources'][n]
 b=overrides[n] if n in overrides else subprocess.check_output(['git','-C',a.repo,'cat-file','blob',r['blob']])
 assert sha(b)==r['sha256'],n
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['blob'],n
 return b
# Recheck every consumed original source and every inherited private/server/IR facet.
checks=0
for n,r in expected.items():
 if n in sources['sources']:continue
 stem=product/Path(*n.split('.'))
 for ext,h in {'.lean':r['source'],**r['facets']}.items():
  f=stem.with_suffix(ext); assert f.is_file() and sha(f.read_bytes())==h,(n,ext); checks+=1
with tempfile.TemporaryDirectory(prefix='mips-f664-',dir=a.tmp_parent) as tmp:
 t=Path(tmp); lib=a.proof_tier.resolve() if a.proof_tier else t/'proof';lib.mkdir(exist_ok=True)
 env={**os.environ,'PATH':str(sdk/'bin')+':'+os.environ['PATH'],'LEAN_PATH':str(lib)+':'+str(product)}
 def run(args,cwd=lib):
  x=subprocess.run([str(z)for z in args],cwd=cwd,env=env,text=True,capture_output=True)
  if x.returncode:raise RuntimeError(f'{args[-1]} exited {x.returncode}\n{x.stdout}\n{x.stderr}')
  return x.stdout,x.stderr
 for n in sources['order']:
  f=lib/(n+'.lean'); b=source(n)
  if a.proof_tier:
   assert f.read_bytes()==b,n
   for ext,h in expected[n]['facets'].items():assert sha(f.with_suffix(ext).read_bytes())==h,(n,ext)
  else:
   f.write_bytes(b);out,_=run([sdk/'bin/lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f])
   assert 'sorryAx' not in out and 'declaration uses' not in out,n
 def inspect(n):
  stem=(lib/n) if n in sources['sources'] else product/Path(*n.split('.'))
  f=stem.with_suffix('.lean'); deps={}
  out,_=run([sdk/'bin/lean','--deps',f])
  for name in out.splitlines():
   x=Path(name)
   if x.is_relative_to(sdk):continue
   root=lib if x.is_relative_to(lib) else product
   assert x.is_relative_to(root),x
   m='.'.join(x.relative_to(root).with_suffix('').parts); deps[m]=sha(x.read_bytes())
  assert set(deps)==set(expected[n]['direct']),(n,'direct dependency set')
  return n,{'source':sha(f.read_bytes()),'direct':deps,'facets':{ext:sha(stem.with_suffix(ext).read_bytes()) for ext in expected[n]['facets']},'physical':len(f.read_bytes().splitlines())}
 with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:records=dict(pool.map(inspect,sorted(expected)))
 for n,r in records.items():
  for dep,h in r['direct'].items():assert records[dep]['facets']['.olean']==h,(n,dep)
 run([sdk/'bin/leanchecker','GroupMain'])
 inputs=fixtures(a.repo,t/'fixtures');env['MIPS_REGRESSION']=str(t/'fixtures')
 out,err=run([sdk/'bin/lean',here/'Regression.lean'])
 assert out==(here/'cases.log').read_text(), '32 actual Main controls differ'
 assert err==(here/'cases.stderr').read_text(),'Main stderr differs'
 report={'source':'f6645b382e4a20170597d276320fb18972cc3a0e','modules':len(records),'physical':sum(r['physical']for r in records.values()),'edges':sum(len(r['direct'])for r in records.values()),'originalFacetChecks':checks,'freshProofModules':0 if a.proof_tier else len(sources['order']),'actualMainCommands':32,'publications':24,'refusals':8,'kernel':'GroupMain: PASS','inputs':inputs,'records':records}
 if a.report:a.report.write_bytes(gzip.compress(json.dumps(report,sort_keys=True,separators=(',',':')).encode(),mtime=0))
 print(json.dumps({k:v for k,v in report.items()if k not in ('records','inputs')},sort_keys=True))
