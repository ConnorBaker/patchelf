import argparse, json, hashlib, shutil, subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for k in ['cli','fixtures','work','qemu','sysroot']: ap.add_argument('--'+k,type=Path,required=True)
a=ap.parse_args();a.work.mkdir()
def run(xs): return subprocess.run(list(map(str,xs)),capture_output=True,timeout=12)
def query(path):return run([a.cli,'--print-rpath',path]).stdout.decode().strip()
for z in ['a','b']: shutil.copytree(a.fixtures/z,a.work/z)
cases={}
for family in ['aa','ab','ba','bb']:
 src=a.work/family;shutil.copy2(a.fixtures/family,src);old=src.read_bytes();cases[family]={}
 for key,ws in {'add':['--add-rpath','$ORIGIN/a'],'shrink':['--shrink-rpath'],'remove':['--remove-rpath'],'set-remove':['--set-rpath','$ORIGIN/b','--remove-rpath'],'set-needed':['--set-rpath','$ORIGIN/b','--replace-needed','libchoice.so','libchoice.so']}.items():
  dest=a.work/(family+'-'+key);dest.write_bytes(b'sentinel'); dest.chmod(0o755)
  r=run([a.cli,*ws,'--output',dest,src]);o=dest.read_bytes();record={'exit':r.returncode,'error':r.stderr.decode().strip()}
  if r.returncode: assert o==b'sentinel'
  else:
   record.update(section=query(dest),guest=run([a.qemu,'-L',a.sysroot,dest]).returncode,same=(o==old))
  assert src.read_bytes()==old
  cases[family][key]=record
 print(family,file=__import__('sys').stderr)
print(json.dumps({'sha256':hashlib.sha256(a.cli.read_bytes()).hexdigest(),'cases':cases},indent=2))
