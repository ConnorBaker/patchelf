"""Exercise the actual wrapper from a caller directory with spaces; no proof rebuild."""
import argparse, hashlib, json, os, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lake',required=True,type=Path);p.add_argument('--mathlib',required=True,type=Path);p.add_argument('--imports',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args()
base=Path(__file__).resolve().parents[1];out=a.out.resolve();out.mkdir(exist_ok=False)
caller=out/'caller with spaces';caller.mkdir();(caller/'relative sources').mkdir();(caller/'relative outputs').mkdir()
source=base/'fixtures/apt.elf';input=caller/'relative sources/apt source.elf';input.write_bytes(source.read_bytes())
env=os.environ.copy();env.update(LEAN_SDK_LAKE=str(a.lake.resolve()),MATHLIB_ROOT=str(a.mathlib.resolve()),RUNTIME_NEWTEXT_IMPORTS=str(a.imports.resolve()))
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(args):
 r=subprocess.run([str(base/'set-runpath'),*args],cwd=caller,env=env,text=True,capture_output=True)
 return {'args':args,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
(caller/'fixtures').mkdir();(caller/'fixtures/apt.elf').write_bytes(source.read_bytes())
readme=run(['fixtures/apt.elf','apt-with-runpath.elf','$ORIGIN/lib'])
assert readme['exit']==0 and sha(caller/'apt-with-runpath.elf')=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886',readme
positive=run(['relative sources/apt source.elf','relative outputs/apt with runpath.elf','$ORIGIN/lib'])
target=caller/'relative outputs/apt with runpath.elf'
assert positive['exit']==0,positive
assert sha(target)=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886'
assert sha(input)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
# Source rejection must neither create a destination nor replace an existing file.
rejected=run(['relative sources/apt source.elf','relative outputs/rejected new.elf','x'*2048])
assert rejected['exit']!=0 and 'source outside new-text runtime profile' in rejected['stderr'],rejected
assert not (caller/'relative outputs/rejected new.elf').exists()
sentinel=caller/'relative outputs/existing file.elf';sentinel.write_bytes(b'keep on failure')
existing=run(['relative sources/apt source.elf','relative outputs/existing file.elf','x'*2048])
assert existing['exit']!=0 and sentinel.read_bytes()==b'keep on failure'
usage=run([]);assert usage['exit']!=0 and 'expected INPUT OUTPUT PATH' in usage['stderr']
(out/'report.json').write_text(json.dumps({'status':'pass','scope':'actual wrapper execution using supplied established imports; no proof rebuild','source_sha256':sha(input),'output_sha256':sha(target),'readme_command':readme,'positive':positive,'rejected_new':rejected,'rejected_existing':existing,'usage':usage},indent=2)+'\n')
print(out/'report.json')
