"""Prepare an empty working directory with the verified ADD inputs and archived baseline."""
from pathlib import Path
import sys, subprocess, shutil, json, gzip, hashlib, os
packet=Path(__file__).resolve().parent
repo,work,lower=map(Path,sys.argv[1:])
work.mkdir(exist_ok=False)
for f in packet.glob('*.py'):
 if f.name!='prepare.py':shutil.copyfile(f,work/f.name)
for f in packet.glob('*.lean'):shutil.copyfile(f,work/f.name)
(work/'upper').symlink_to(lower.resolve(),target_is_directory=True)
(work/'MainOnly.lean').write_text('import Patchelf.Main\n')
relative=Path('research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage')
def read(rev,path):return subprocess.check_output(['git','-C',repo,'show',rev+':'+str(path)])
baseline='43c4a7b873ddf403637ce659968daec89cf7fccb'
roster=json.loads(gzip.decompress(read(baseline,relative/'normal-native-d11194a45/suite/installed.json.gz')))['files']
(work/'corpus.json').write_text(json.dumps(roster))
provider=gzip.decompress(read('c709f380f6f6b4ebc95bf95d7712b233627c356e',relative/'operation-retention/contexts-c623/long-directory-name.gz'))
(work/'libaudit917.so').write_bytes(provider);(work/'libaudit917.so').chmod(0o755)
old='301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8'
archive=Path.home()/'.cache/patchelf-research/verified-native'/old/'patchelf.zst'
with (work/'old').open('wb') as f:subprocess.run(['zstd','-qdc',archive],check=True,stdout=f)
assert hashlib.sha256((work/'old').read_bytes()).hexdigest()==old
(work/'old').chmod(0o755)
