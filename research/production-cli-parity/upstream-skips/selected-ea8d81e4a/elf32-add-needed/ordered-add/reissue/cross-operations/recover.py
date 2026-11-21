"""Recover the four tiny existing inputs and shared case70 readers from Git."""
import gzip, hashlib, io, subprocess, sys, tarfile
from pathlib import Path
repo,dest=map(Path,sys.argv[1:]);dest.mkdir(exist_ok=False)
def git(pin,path):return subprocess.check_output(['git','show',pin+':'+path],cwd=repo)
for name,digest in [('add-needed-anchor','016de4feacf1c0d60ded1140ab099ba4ab5b480e1e8f73a0f2963f539e6315dc'),('add-needed-anchor-stripped','30b16d25f1b1dad852a184da098def8136f19fdc26eb0c5b11370d5533237995')]:
 b=gzip.decompress(git('804acd756','lean/tests/fixtures/'+name+'.elf.gz'))
 assert hashlib.sha256(b).hexdigest()==digest
 (dest/name).write_bytes(b)
p='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/fixtures.tar.gz'
with tarfile.open(fileobj=io.BytesIO(git('3cdde85c47',p)),mode='r:gz') as t:
 for name,digest in [('libfoo.so','3cf982ec86f9a9875c7a84c1088e7f63529ba89da479218d901946b095aa4135'),('libbar.so','69b30fc6bf979c3375df2c1b69f18614b76ed3684e47257c4da96b146779f43f')]:
  b=t.extractfile('lld/'+name).read();assert hashlib.sha256(b).hexdigest()==digest
  (dest/name).write_bytes(b)
for name in ['add-needed-anchor.py','elf32_roles.py']:(dest/name).write_bytes(git('804acd756','lean/tests/fixtures/'+name))
