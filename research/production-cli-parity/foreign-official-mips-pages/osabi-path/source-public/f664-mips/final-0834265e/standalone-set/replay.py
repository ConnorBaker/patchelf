"""Replay the MIPS-only standalone SET bridge; reuse exact0834 product, no native build."""
import argparse,gzip,hashlib,io,json,os,subprocess,tarfile,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--lib',type=Path,required=True)
p.add_argument('--proof-tier',type=Path,help='existing final225 tier; standalone/ contains this successor')
p.add_argument('--report',type=Path);p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'));a=p.parse_args()
here=Path(__file__).resolve().parent;repo=a.repo.resolve();sdk=a.sdk.resolve();product=a.lib.resolve();sha=lambda b:hashlib.sha256(b).hexdigest()
rev='767ddd454';base='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/f664-mips';final=base+'/final-0834265e'
def git(r,p):return subprocess.check_output(['git','-C',repo,'show',r+':'+p])
def load(r,p):return json.loads(gzip.decompress(git(r,p)))
old=json.loads(git(rev,final+'/base.json'));sources=load(old['revision'],old['path']+'/sources.json.gz');record=load(rev,final+'/bindings.json.gz');expected=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
with tarfile.open(fileobj=io.BytesIO(gzip.decompress(git(old['revision'],old['path']+'/source-overrides.tar.gz'))))as ar:overrides={m.name[:-5]:ar.extractfile(m).read()for m in ar.getmembers()}
for n in ['ModeFile','ModePublication']:overrides[n]=git(rev,final+'/source/'+n+'.lean')
local={p.stem:p.read_bytes()for p in (here/'source').glob('*.lean')}
def source(n):
 if n in local:return local[n]
 if n in overrides:return overrides[n]
 return subprocess.check_output(['git','-C',repo,'cat-file','blob',sources['sources'][n]['blob']])
checks=0
for n,r in record.items():
 if n in sources['sources']:continue
 stem=product/Path(*n.split('.'))
 for ext,h in {'.lean':r['source'],**r['facets']}.items():assert sha(stem.with_suffix(ext).read_bytes())==h,(n,ext);checks+=1
assert checks==710
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00'in subprocess.check_output([sdk/'bin/lean','--version'],text=True)
with tempfile.TemporaryDirectory(prefix='mips-standalone-set-',dir=a.tmp_parent)as tmp:
 t=Path(tmp);lib=t/'proof';lib.mkdir();roots=[lib,product]
 if a.proof_tier:roots=[a.proof_tier.resolve()/'standalone',a.proof_tier.resolve(),product]
 env={**os.environ,'PATH':str(sdk/'bin')+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,roots))}
 def run(cmd):
  x=subprocess.run(list(map(str,cmd)),cwd=lib,env=env,capture_output=True,text=True)
  assert x.returncode==0,(cmd,x.returncode,x.stdout,x.stderr)
  return x.stdout,x.stderr
 done=set();fresh=[]
 def build(n):
  if n in done:return
  for dep in expected[n]['direct']:build(dep)
  if n in local or n in sources['sources']:
   b=source(n);assert sha(b)==expected[n]['source'],n
   if a.proof_tier:
    f=next(r/(n+'.lean')for r in roots[:-1]if(r/(n+'.lean')).is_file());assert f.read_bytes()==b,n
    for ext,h in expected[n]['facets'].items():assert sha(f.with_suffix(ext).read_bytes())==h,(n,ext)
   else:
    f=lib/(n+'.lean');f.write_bytes(b);out,err=run([sdk/'bin/lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f]);assert 'sorryAx'not in out and not err;fresh.append(n)
  done.add(n)
 build('PublicFile');actual={}
 for n in sorted(done):
  stem=next((r/Path(*n.split('.'))for r in roots if(r/Path(*n.split('.'))).with_suffix('.lean').is_file()))
  f=stem.with_suffix('.lean');out,_=run([sdk/'bin/lean','--deps',f]);deps={}
  for raw in out.splitlines():
   z=Path(raw)
   if z.is_relative_to(sdk):continue
   root=next(r for r in sorted(roots,key=lambda r:len(str(r)),reverse=True) if z.is_relative_to(r));deps['.'.join(z.relative_to(root).with_suffix('').parts)]=sha(z.read_bytes())
  assert set(deps)==set(expected[n]['direct']),(n,'imports')
  actual[n]={'source':sha(f.read_bytes()),'physical':len(f.read_bytes().splitlines()),'nonblank':sum(bool(x.strip())for x in f.read_bytes().splitlines()),'direct':deps,'facets':{ext:sha(stem.with_suffix(ext).read_bytes())for ext in expected[n]['facets']}}
 for n,r in actual.items():
  for dep,h in r['direct'].items():assert actual[dep]['facets']['.olean']==h,(n,dep)
 run([sdk/'bin/leanchecker','PublicFile'])
 fixtureRev='8d7683ef2f9375d7602b9f435108fb4ffeab51ae';fixtureBase='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/'
 inputs=t/'inputs';inputs.mkdir()
 for n in ['fixtures.py','provider-prepared.gz','inputs.json']:(t/n).write_bytes(git(fixtureRev,fixtureBase+n))
 subprocess.run(['python3',t/'fixtures.py',repo,inputs],check=True,capture_output=True)
 shared={};exec(git(fixtureRev,fixtureBase+'replay.py').decode().split('def main(t):')[0],shared)
 fixture=inputs/'fixtures';special=inputs/'special';fixture.mkdir();special.mkdir()
 for f in list(inputs.iterdir()):
  if f.is_file():f.rename(fixture/f.name)
 for n in ['split-order','two-active','watch-high','watch-low']:(special/n).write_bytes(shared['prepare']((fixture/'free.elf').read_bytes(),n))
 outputs=t/'outputs';outputs.mkdir()
 for driver,log in [('FinalCases.lean','cases.log'),('ActualStandalone.lean','actual.log')]:
  text=(here/driver).read_text().replace('"../inputs"',json.dumps(str(inputs))).replace('"../outputs"',json.dumps(str(outputs)))
  f=lib/driver;f.write_text(text);out,err=run([sdk/'bin/lean',f]);assert out==(here/log).read_text()and not err,(driver,out,err)
  if driver=='FinalCases.lean':assert {f.name:sha(f.read_bytes())for f in outputs.iterdir()}==json.loads((here/'output-hashes.json').read_text())
 report={'product':'0834265e405e6e8a8ccaab78c8fdb642c58a1a6c','root':'ModeCommand.verifiedFile','modules':len(actual),'physical':sum(r['physical']for r in actual.values()),'nonblank':sum(r['nonblank']for r in actual.values()),'edges':sum(len(r['direct'])for r in actual.values()),'originalFacetChecks':checks,'fresh':fresh,'kernel':'PASS','sourceOutcomes':16,'exactPublications':10,'actualMainPublications':10,'records':actual}
 if a.report:a.report.write_bytes(gzip.compress(json.dumps(report,sort_keys=True,separators=(',',':')).encode(),mtime=0))
 print(json.dumps({k:v for k,v in report.items()if k not in['records','fresh']}))
