"""Recreate the four pinned original MIPS cases; no compiler or native build."""
from pathlib import Path
import subprocess, gzip, hashlib
REV='b1780f2566d7181a601e4e6bd8c7160a08e613fc'
BASE='research/production-cli-parity/foreign-official-mips-pages/'
def fixtures(repo, dest):
 def git(path): return subprocess.check_output(['git','-C',str(repo),'show',REV+':'+BASE+path])
 prep={}; exec(git('same-spelling-mode/replay.py').decode().split('def main(t):')[0],prep)
 original=bytearray(gzip.decompress(git('version-filename-origin/source.gz')))
 original[772:780]=bytes.fromhex('01000000cd000000')
 split=prep['prepare'](original,'split-order')
 alias={}; exec(git('osabi-path/retained/fixtures.py').decode().split('if __name__')[0],alias)
 dest.mkdir(parents=True,exist_ok=True)
 for name,data in [('genuine',bytes(original)),('split',split),('at7',alias['make'](split,7)),('at8',alias['make'](split,8))]:
  (dest/name).write_bytes(data)
 return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in dest.iterdir()}
