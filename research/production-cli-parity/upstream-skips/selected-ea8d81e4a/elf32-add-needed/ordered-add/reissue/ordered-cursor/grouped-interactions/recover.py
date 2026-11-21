"""Recover existing post-ADD inputs/providers/readers; no compiler or new fixture."""
from pathlib import Path
import io,subprocess,sys,tarfile
repo,d=map(Path,sys.argv[1:]);d.mkdir(exist_ok=False);(d/'data').mkdir()
def git(pin,path):return subprocess.check_output(['git','show',pin+':'+path],cwd=repo)
base='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/'
with tarfile.open(fileobj=io.BytesIO(git('2dcaf38d2',base+'ordered-add/reissue/cross-operations/emitted-files.tar.gz')),mode='r:gz') as t:
 for n in ['add-needed-anchor','add-needed-anchor-stripped']:(d/'data'/(n+'.2')).write_bytes(t.extractfile('native/'+n+'-c5b/foo-bar').read())
with tarfile.open(fileobj=io.BytesIO(git('3cdde85c47',base+'fixtures.tar.gz')),mode='r:gz') as t:
 for n in ['libfoo.so','libbar.so']:(d/'data'/n).write_bytes(t.extractfile('lld/'+n).read())
for n in ['add-needed-anchor.py','elf32_roles.py']:(d/n).write_bytes(git('804acd756','lean/tests/fixtures/'+n))
