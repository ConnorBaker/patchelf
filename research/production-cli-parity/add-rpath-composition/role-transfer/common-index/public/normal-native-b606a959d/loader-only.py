"""Run with one or more native editor paths on the two hash-pinned originals."""
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1')
bash = Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(source) == '564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1'
assert digest(bash) == '7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
env = {k: v for k, v in os.environ.items() if not k.startswith('LD_')}
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
for editor in [None, *sys.argv[1:]]:
    with TemporaryDirectory() as scratch:
        image = source
        if editor:
            image = Path(scratch) / 'ld.so'
            subprocess.run([editor, '--add-rpath', '$ORIGIN/../lib', '--output', image, source], env=env, check=True)
            image.chmod(0o755)
        commands = [['--version'], ['--list', bash], [bash, '--noprofile', '--norc', '-c', 'echo "$BASH_VERSION"; exit 43']]
        codes = [subprocess.run([image, *args], capture_output=True, env=env, timeout=15).returncode for args in commands]
        print(editor or 'original', digest(image), codes)
