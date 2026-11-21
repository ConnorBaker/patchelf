"""Compare the clean Lake build's recorded import closure with the proof donor."""
import hashlib,json,gzip,sys
from pathlib import Path
native_file,proof_file=map(Path,sys.argv[1:]);r=json.load(gzip.open(native_file));p=json.load(gzip.open(proof_file))
def close(n):
 seen=set()
 def go(k):
  if k not in seen:
   seen.add(k)
   for d in p[k]['direct']:go(d)
 go(n);return seen
main=close('Patchelf.Main')
for n in main:
 if n.startswith('Patchelf.'):
  assert r['sources']['lean/'+n.replace('.','/')+'.lean']==p[n]['source'],n
 assert close(n)-{n}==set(r['setups'][n]['imports']),n
diffs={}
missing=[]
for n in sorted(main):
 parts=n.replace('.','/');prefix=('.lake/packages/Cli/' if n.startswith('Cli.') else '')+'.lake/build/lib/lean/'
 for ext,h in p[n]['facets'].items():
  if ext != '.olean' and ext != '.ir':continue
  native=r['roots'][n] if ext=='.olean' else r['artifacts'].get(prefix+parts+ext)
  if native is None:
   missing.append(n+ext);continue
  if native!=h:diffs.setdefault(ext,[]).append(n)
print(json.dumps({'all_project_modules':len(main),'verified_project_sources':len(main)-2,'upstream_cli':r['cli'],'imports_in_compatible_setup_transitive_closures':sum(len(close(n))-1 for n in main),'unconsumed_facets_absent_from_native_import_ledger':missing,'different_compiler_digests':diffs,'native_bindings_sha256':hashlib.sha256(native_file.read_bytes()).hexdigest()},indent=2))
