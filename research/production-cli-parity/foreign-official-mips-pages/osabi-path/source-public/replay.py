"""Source-bound, self-cleaning grouped ABI+SET theorem replay; no native build."""
import argparse,gzip,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--product',required=True,type=Path);p.add_argument('--sdk-bin',required=True,type=Path);p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'));a=p.parse_args()
here=Path(__file__).resolve().parent;repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip());sdk=a.sdk_bin.resolve();product=a.product.resolve()
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output([sdk/'lean','--version'],text=True)
def git(rev,path):return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
def sha(b):return hashlib.sha256(b).hexdigest()
m=json.loads(gzip.decompress((here/'manifest.json.gz').read_bytes()));nodes=m['nodes'];routes=json.loads((here/'routes.json').read_text())
base='research/production-cli-parity/foreign-official-mips-pages/'
with tempfile.TemporaryDirectory(prefix='grouped-public-',dir=a.tmp_parent) as td:
 t=Path(td);src=t/'src';lib=t/'lib';src.mkdir();lib.mkdir()
 env=dict(os.environ,LEAN_PATH=str(lib)+':'+str(product),PATH=str(sdk)+':'+os.environ['PATH'],GROUP_CASE_DIR=str(t))
 for n,r in routes.items():
  rel=Path(*n.split('.'))
  if 'product' in r:
   f=product/r['product'];assert sha(f.read_bytes())==nodes[n]['source'],(n,'source')
   for ext in ['olean','olean.private','olean.server','ir']:
    if ext in nodes[n]:assert sha(f.with_suffix('.'+ext).read_bytes())==nodes[n][ext],(n,ext)
  else:
   b=(here/r['local']).read_bytes() if 'local' in r else git(r['commit'],r['path'])
   assert sha(b)==nodes[n]['source'],n
   f=src/rel.with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
 # Reuse the canonical genuine source and existing split-order/alias constructors.
 free=gzip.decompress(git('8d7683ef2',base+'mode-only/native-799efe3a/fixtures/free.elf.gz'))
 scope={};exec(git('8d7683ef2',base+'same-spelling-mode/replay.py').decode().split('def main(t):')[0],scope)
 b=bytearray(gzip.decompress(git('471decca',base+'version-filename-origin/source.gz')));b[772:780]=bytes.fromhex('01000000cd000000');split=scope['prepare'](b,'split-order')
 alias={};exec(git('902e35478',base+'osabi-path/retained/fixtures.py').decode().split('if __name__')[0],alias)
 inputs={'free':free,'split':split,**{'at'+str(i):alias['make'](split,i) for i in [7,8]}}
 expected=json.loads((here/'controls.json').read_text())
 for n,b in inputs.items():
  assert sha(b)==expected['inputs'][n],n
  (t/n).write_bytes(b)
 done=set()
 def build(n):
  if n in done:return
  for dep in nodes[n]['imports']:build(dep)
  if 'product' not in routes[n]:
   f=src/Path(*n.split('.')).with_suffix('.lean')
   run=subprocess.run([sdk/'lean','--root',src,'-DwarningAsError=true','-o',lib/Path(*n.split('.')).with_suffix('.olean'),f],env=env,cwd=src,text=True,capture_output=True)
   if run.returncode:raise RuntimeError(n+'\n'+run.stdout+run.stderr)
   assert 'sorryAx' not in run.stdout,(n,run.stdout)
   if n=='GroupFileCases':assert run.stdout==(here/'cases.log').read_text(),run.stdout
   print(run.stdout,end='')
   actual=set()
   for line in subprocess.check_output([sdk/'lean','--deps',f],env=env,cwd=src,text=True).splitlines():
    q=Path(line)
    for root in [lib,product]:
     if q.is_relative_to(root):actual.add(q.relative_to(root).with_suffix('').as_posix().replace('/','.'))
   assert actual==set(nodes[n]['imports']),(n,actual,nodes[n]['imports'])
  done.add(n)
 for root in m['roots']:build(root)
 subprocess.run([sdk/'leanchecker','GroupFile'],env=env,cwd=src,check=True)
 for name,digest in expected['outputs'].items():assert sha((t/'outputs'/name).read_bytes())==digest,name
 assert not any((t/'outputs').glob('at7-*'))
 print(f'{len(done)} source inputs bound; GroupFile kernel PASS; 12 predictions and four source refusals match')
