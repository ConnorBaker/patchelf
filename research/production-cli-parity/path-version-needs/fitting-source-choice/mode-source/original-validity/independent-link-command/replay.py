"""Run from the command line on Linux/AArch64 using two editor builds and a Nix scanner."""
import argparse,gzip,hashlib,json,os,struct,subprocess,sys
from pathlib import Path
cli=argparse.ArgumentParser()
for arg in ('f8','f676','scanner','lean','lower-imports','product-imports','work'):
 cli.add_argument('--'+arg,type=Path,required=True)
a=cli.parse_args()
here=Path(__file__).resolve().parent
out=a.work.resolve()
out.mkdir()
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,**kwargs):return subprocess.run(cmd,check=True,**kwargs)
for name,f in [('source','source.so'),('providers','providers/libhiapi.so'),('alternate','alternate/libhiapi.so')]:
 dest=out/f;dest.parent.mkdir(exist_ok=True);dest.write_bytes(gzip.decompress((here/(name+'.so.gz')).read_bytes()))
src=(out/'source.so').read_bytes()
h=struct.unpack_from('<Q',src,40)[0]
assert sha(src)=='55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
for which,idx in [('otherstr',18),('self',7),('matched',20)]:
 b=bytearray(src);struct.pack_into('<I',b,h+7*64+40,idx)
 if which=='matched':
  struct.pack_into('<H',b,60,21)
  struct.pack_into('<IIQQQQIIQQ',b,h+20*64,0,3,0,0,150000,156,0,0,1,0)
  b[150000:150069]=src[2560:2629]
 (out/('link-6ffffffe-'+which+'.so')).write_bytes(b)
for label in ('f8','f676'):
 root=out/label
 run([sys.executable,here/'controls.py','--editor',getattr(a,label).resolve(),'--fixtures',out,'--matched',out/'link-6ffffffe-matched.so','--original',out/'source.so','--providers',out/'providers','--alternate',out/'alternate','--scanner',a.scanner.resolve(),'--out',root])
 v=json.loads((root/'receipt.json').read_text());exp=json.loads((here/(label+'.json')).read_text())
 # Build IDs may differ for locally linked products; match full input/output semantics and diagnostics.
 assert v['sources']==exp['sources'] and v['results']==exp['results'],label
e=dict(os.environ,LEAN_PATH=str(a.lower_imports.resolve()))
root=out/'f8'
for k in ('original','matched','distinct','self'):
 for m in ('rpath','runpath'):
  f=root/(k+'-lower-'+m+'.so')
  p=subprocess.run([a.lean,'-j1','--run',here/'AlternativeModes.lean',root/(k+'.so'),f,m],env=e,text=True,capture_output=True)
  assert (p.returncode!=0)==(k=='self') and f.exists()==(k!='self')
  (root/(k+'-lower-'+m+'.log')).write_text(p.stdout+p.stderr)
run([sys.executable,here/'lower.py',root,a.scanner.resolve(),out/'alternate'])
assert json.loads((root/'lower.json').read_text())==json.loads((here/'lower.json').read_text())
run([sys.executable,here/'slot_grid.py',out,str(out/'alternate')])
for label in ('f8','f676'):
 assert json.loads((out/label/'slot-values.json').read_text())==json.loads((here/(label+'-slots.json')).read_text())
env=dict(os.environ,LEAN_PATH=str(a.product_imports.resolve()))
for k in ('original','matched','distinct'):
 root=out/'f676'
 p=run([a.lean,'-j1','--run',here/'RoleGrid.lean',root/(k+'.so'),root/(k+'-rpath.out'),root/(k+'-runpath.out')],env=env,capture_output=True,text=True)
 assert p.stdout.count('Except.ok ()')==2,p.stdout
print('16 ordinary edits; 8 lower calls; 26 loaded array reads; 6 full role checks')
