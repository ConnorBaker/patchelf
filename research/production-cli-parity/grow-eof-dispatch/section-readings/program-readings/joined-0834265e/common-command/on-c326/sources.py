"""Retain the sources of the authenticated b61 source-only replay in a caller-owned empty directory."""
import shutil, subprocess, sys
from pathlib import Path

repo,d=map(lambda p:Path(p).resolve(),sys.argv[1:])
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-b61d'
pin='217fe892a632915bf1204e36d49d797fbbb70328'
def read(n):
    return subprocess.check_output(['git','-C',repo,'show',pin+':'+q+'/'+n])
previous=d/'previous'
previous.mkdir(exist_ok=True)
for n in ['bindings.json.gz','replay.py','family.py','fam-path','width-expected.log','cross-expected.log','MipsPublication.patch','routes.json','CacheDefault.lean','controls.py']:
    (previous/n).write_bytes(read(n))
# The frozen replay checks both the predecessor and adapted source digests before its temporary directory is closed.
point="    if not a.sources_only:"
script=(previous/'replay.py').read_text()
assert script.count(point)==1
script=script.replace(point,"    shutil.copytree(src, packet.parent/'joined', dirs_exist_ok=True)\n"+point)
(previous/'retain-sources.py').write_text(script)
subprocess.run([sys.executable,previous/'retain-sources.py','--repo',repo,'--sources-only'],check=True)
