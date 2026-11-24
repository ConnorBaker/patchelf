"""Observe a real package after SET on writable and full debug destinations."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def trial(tool, originals):
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name in ('main', 'libfoo.so', 'libbar.so'):
            shutil.copyfile(originals/name, d/name)
        source = d/'main'
        dst = d/'moved'
        env = {k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','PATCHELF_DEBUG')}
        for mode in ('quiet','debug','full'):
            dst.write_bytes(b'sentinel')
            dst.chmod(0o751)
            target = Path('/dev/full') if mode == 'full' else d/'trace'
            with target.open('wb') as sink:
                r = subprocess.run([tool,'--force-rpath','--set-rpath','$ORIGIN','--output','moved','main'],
                                   env=env if mode=='quiet' else env|{'PATCHELF_DEBUG':'1'},
                                   cwd=d,stdout=subprocess.PIPE,stderr=sink)
            b = dst.read_bytes()
            row = dict(rc=r.returncode, stdout=r.stdout.decode(), mode=oct(dst.stat().st_mode & 0o777),
                       file=hashlib.sha256(b).hexdigest(), trace=None if mode=='full' else target.read_bytes().decode())
            if b != b'sentinel':
                q = subprocess.run([tool,'--print-rpath',dst],env=env,capture_output=True,check=True)
                g = subprocess.run([dst],env=env,cwd='/',capture_output=True)
                row.update(path=q.stdout.decode(), guest=[g.returncode,g.stdout.decode(),g.stderr.decode()])
                assert q.stdout==b'$ORIGIN\n' and g.returncode==46 and g.stdout.endswith(b'Result is 46\n')
            results[mode] = row
        assert results['debug']['file']==results['quiet']['file'] and results['quiet']['rc']==results['debug']['rc']==0
    return results


if __name__ == '__main__':
    files = Path(sys.argv[1]).resolve()
    print(json.dumps({Path(a).name:trial(Path(a).resolve(),files) for a in sys.argv[2:]}, indent=2))
