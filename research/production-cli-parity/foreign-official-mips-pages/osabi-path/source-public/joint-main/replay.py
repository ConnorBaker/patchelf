"""Rebuild the complete grouped process theorem from frozen sources and the pinned SDK."""
import argparse,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sdk',type=Path,required=True)
p.add_argument('--cli',type=Path,help='pinned lean4-cli package source root if absent from the tiers')
p.add_argument('--tier',type=Path,action='append',default=[],help='optional source lookup directories for lean4-cli')
p.add_argument('--report',type=Path,help='save fresh source, compiled facet and actual dependency hashes')
p.add_argument('--native-zst',type=Path,help='optional selected df2b697a native')
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
a=p.parse_args();sdk=a.sdk.resolve();here=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def git(rev,path):return subprocess.check_output(['git','-C',a.repo,'show',rev+':'+path])
def obj(n):return json.loads(gzip.decompress((here/n).read_bytes()))
ledger=obj('main.json.gz')
routes=json.loads((here/'routes.json').read_text())
rev='b1780f2566d7181a601e4e6bd8c7160a08e613fc'
prefix='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/'
old=json.loads(git(rev,prefix+'routes.json'))
def source(n):
 r=routes[n]
 if 'external' in r:
  b=next((p.read_bytes() for d in [*a.tier,*([a.cli] if a.cli else [])] for p in [d/r['external']] if p.is_file() and sha(p.read_bytes())==r['sha256']),None)
  if b is None:
   vendor='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor/'
   b=gzip.decompress(git('b17aacb0a',vendor+n+'.lean.gz'))
 elif 'remove_diagnostic' in r:
  q=old[n];raw=git(rev,prefix+q['local']) if 'local' in q else git(q['commit'],q['path'])
  b=raw.split(b'\ndef main (args : List String)',1)[0].rstrip()+b'\n'
 elif 'baseline' in r:
  q=old[r['baseline']];b=git(rev,prefix+q['local']) if 'local' in q else git(q['commit'],q['path'])
 elif 'rev' in r:b=git(r['rev'],r['path'])
 else:b=(here/r['local']).read_bytes()
 assert sha(b)==r['sha256'],n
 return b
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output([sdk/'bin/lean','--version'],text=True)
with tempfile.TemporaryDirectory(dir=a.tmp_parent,prefix='grouped-process-') as tmp:
 t=Path(tmp);src=t/'src';lib=t/'lib';lib.mkdir();src.mkdir();env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
 def run(*args):
  proc=subprocess.run(args,cwd=src,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  if proc.returncode:raise RuntimeError(f'{args[-1]}: {proc.stdout}')
  return proc.stdout
 (t/'version').write_bytes(git('d9e9a3d886130cb6415f506c7683824bd074c45b','version'))
 def materialize(n):
  s=src/Path(*n.split('.')).with_suffix('.lean');s.parent.mkdir(parents=True,exist_ok=True);s.write_bytes(source(n));return s
 built={};fresh=[];records={}
 def build(n):
  if n in built:return
  q=ledger[n]
  for dep in q['direct']:build(dep)
  s=materialize(n);assert sha(s.read_bytes())==q['source']
  rel=s.relative_to(src).with_suffix('.olean');out=lib/rel;out.parent.mkdir(exist_ok=True,parents=True)
  actual={}
  for path in run(sdk/'bin/lean','--deps',s).splitlines():
   f=Path(path)
   if f.is_relative_to(sdk):continue
   assert f.is_relative_to(lib),f
   actual['.'.join(f.relative_to(lib).with_suffix('').parts)]=sha(f.read_bytes())
  assert set(actual)==set(q['direct']),n
  fresh.append(n)
  log=run(sdk/'bin/lean','-s','131072','--root',src,'-DwarningAsError=true','-o',out,s)
  assert 'sorryAx' not in log and 'declaration uses' not in log,(n,log)
  built[n]=sha(out.read_bytes())
  assert actual=={dep:built[dep] for dep in q['direct']},n
  facets={ext:sha(out.with_suffix('.'+ext).read_bytes()) for ext in
          ('olean','olean.private','olean.server','ir') if out.with_suffix('.'+ext).is_file()}
  records[n]={'source':sha(s.read_bytes()),'direct':actual,'facets':facets}
 build('GroupMain')
 run(sdk/'bin/leanchecker','GroupMain')
 # Detached diagnostic remains executable without introducing another main into the process theorem.
 cli=materialize('OriginalTablesCLI')
 base=prefix.rsplit('osabi-path/',1)[0]
 prep={};exec(git(rev,base+'same-spelling-mode/replay.py').decode().split('def main(t):')[0],prep)
 b=bytearray(gzip.decompress(git(rev,base+'version-filename-origin/source.gz')));b[772:780]=bytes.fromhex('01000000cd000000');split=prep['prepare'](b,'split-order')
 alias={};exec(git(rev,base+'osabi-path/retained/fixtures.py').decode().split('if __name__')[0],alias)
 for n,b in [('split',split),('at7',alias['make'](split,7)),('at8',alias['make'](split,8))]:(t/n).write_bytes(b)
 assert run(sdk/'bin/lean','--run',cli,t/'split',t/'at7',t/'at8')==(here/'diagnostic.log').read_text()
 env['GROUPED_INPUTS']=str(t);env['GROUPED_OUTPUTS']=str(t/'output')
 assert run(sdk/'bin/lean',materialize('FileCases'))==(here/'cases.log').read_text()
 outputs={f.name:sha(f.read_bytes()) for f in (t/'output').iterdir()}
 assert outputs==json.loads((here/'outputs.json').read_text())
 if a.native_zst:
  subprocess.run([os.sys.executable,here/'normal.py',a.native_zst,t,t/'output',t/'native.json'],check=True)
  assert json.loads((t/'native.json').read_text())==json.loads((here/'normal.json').read_text())
 report={n:built[n] for n in sorted(built) if built[n]!=ledger[n]['artifact']}
 print(f'{len(built)} project modules; {len(fresh)} fresh; {len(report)} fresh artifacts differ from the recorded VM setup; GroupMain kernel and original diagnostic passed')
 if a.report:
  with a.report.open('wb') as stream:
   stream.write(gzip.compress(json.dumps(records,sort_keys=True,separators=(',',':')).encode(),mtime=0))
