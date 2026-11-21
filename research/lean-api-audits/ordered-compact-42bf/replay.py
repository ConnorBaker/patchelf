"""Recompile the four Maps reverse clients and migrated proofs over the 42bf frozen source."""
import argparse, gzip, hashlib, json, os, pathlib, re, shutil, struct, subprocess, tempfile
P=pathlib.Path
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(args, **kw): return subprocess.run(args,check=True,**kw)
a=argparse.ArgumentParser()
for x in ['repo','frozen','sdk']: a.add_argument('--'+x,type=P,required=True)
a.add_argument('--nix',type=P)
a=a.parse_args(); repo,fr,sdk=map(P.resolve,[a.repo,a.frozen,a.sdk]); here=P(__file__).resolve().parent
rev='42bfde9a0ee214e415107ce7b4c00a8011b51130'; parent=fr/'product/lean'
bound=json.loads(gzip.decompress((fr/'bindings.json.gz').read_bytes())); assert bound['revision']==rev
def git(rev,path): return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
compact='research/dynamic-path-window/insertion/placement/comparison/production-removal/Compact.lean'
interior='research/production-cli-parity/ordered-dynamic-strings/compact-callers/'
changed={'Patchelf.CLI.Maps','Patchelf.CLI.RenameNames','Patchelf.CLI.Flags','Patchelf.Main'}
assert changed=={'Patchelf.CLI.Maps'}|{n for n,v in bound['setups'].items() if 'Patchelf.CLI.Maps' in v['imports']}
for k,v in bound['artifacts'].items(): assert sha(parent/k)==v,k
with tempfile.TemporaryDirectory() as tmp:
 d=P(tmp); src=d/'lean'; src.mkdir(); lib=d/'lib'; lib.mkdir(); base=parent/'.lake/build/lib/lean'; srcver=d/'version'; srcver.write_bytes(git(rev,'version')); os.chdir(src)
 # Shadow the exact parent module tree. Files are symlinks until replaced by a fresh product.
 for f in base.rglob('*'):
  dest=lib/f.relative_to(base)
  if f.is_dir(): dest.mkdir(exist_ok=True,parents=True)
  elif f.is_file(): dest.symlink_to(f)
 env=os.environ|{'LEAN_PATH':str(lib)+':'+str(parent/'.lake/packages/Cli/.lake/build/lib/lean')}
 def lean(*args):run([sdk/'bin/lean',*args],env=env)
 def compile(n):
  f=P(n.replace('.','/')); out=lib/(str(f)+'.olean')
  for ext in ['.olean','.ir','.olean.private','.olean.server']:
   shadow=lib/(str(f)+ext)
   if shadow.is_symlink():shadow.unlink()
  lean('-DwarningAsError=true','-o',out,str(f)+'.lean')
 for n in sorted(changed,key=lambda n:len(bound['setups'][n]['imports'])):
  f=P(n.replace('.','/')+'.lean'); f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(git(rev,'lean/'+str(f)))
  if n=='Patchelf.CLI.Maps':
   old=f.read_text().split('def compactDynamicRows',1)[1].split('def removeNeededManyBytes',1)[0]
   assert 'def original'+old in (here/'Equiv.lean').read_text()
   run(['patch','--quiet',f,here/'maps.patch'])
  compile(n)
 P('Compact.lean').write_bytes(git(rev,compact));run(['patch','--quiet','Compact.lean',here/'trailing.patch'])
 for n in ['CompactPair','Readback','Cases']:P(n+'.lean').write_bytes(git('5cd4f1101',interior+n+'.lean'))
 run(['patch','--quiet','CompactPair.lean',here/'interior.patch'])
 for n in ['Equiv','MipsReferent','StopCase','Trial']:shutil.copy(here/(n+'.lean'),src)
 for n in ['Compact','CompactPair','Readback','Cases','Equiv','MipsReferent']:compile(n)
 for n in ['Compact','Readback','Equiv','MipsReferent']:run([sdk/'bin/leanchecker',n],env=env)
 if a.nix:
  n=a.nix.resolve(); exp=json.loads((here/'native-queries.json').read_text())
  assert sha(n)==next(iter(exp.values()))[0] and sha(fr/'native')==bound['native']
  for name,cmd in [('needed',['--remove-needed','libmimalloc.so.3']),('path',['--remove-rpath'])]:
   out=d/(name+'.new'); old=d/(name+'.old')
   lean('--run','Trial.lean',*cmd,'--output',out,n);run([fr/'native',*cmd,'--output',old,n])
   assert out.read_bytes()==old.read_bytes() and sha(out)==exp[out.name][0]
  b=bytearray(n.read_bytes()); off=4047296+39*16; assert b[off:off+16]==bytes(16)
  struct.pack_into('<Q',b,off+8,0xc0ffee); marked=d/'nix.noncanonical';marked.write_bytes(b)
  lean('--run','StopCase.lean',marked,d/'typed-stop.so',d/'class-stop.so')
  for f in [marked,d/'typed-stop.so',d/'class-stop.so']:assert sha(f)==exp[f.name][0]
  ld=re.search(r'interpreter: (.*?)\]',subprocess.check_output(['readelf','-l',n],text=True))[1]
  libs=re.search(r'RUNPATH.*?\[(.*?)\]',subprocess.check_output(['readelf','-d',n],text=True))[1]
  for f in ['needed.new','path.new','nix.noncanonical','typed-stop.so','class-stop.so']:
   assert subprocess.check_output([ld,'--library-path',libs,d/f,'--version'],text=True).strip()==exp[f][2]
 print('PASS')
