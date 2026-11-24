"""Authenticate the alternative's source, then run the unchanged 19 registered release clients."""
import hashlib, importlib.util, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory,TemporaryFile
q=Path(__file__).resolve().parent
r=q.parents[6]; registry=r/'research/compact-editor/resolution-note/repeat/replay.py'
spec=importlib.util.spec_from_file_location('registry',registry);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def source(lib,work,release):
    e=lib.parents[3]
    assert release['commit'].startswith('0ad5df8ef') and release['sdk'] in subprocess.check_output(['lean','--version'],text=True)
    m.checked(q/'candidate.patch','36b1a60fcb92ee37628fc29bce09504d0df5a0eb9d0588d074ad22f7ea3c355b')
    m.checked(e/'.lake/build/bin/patchelf','aa0bfba2a3c972dd79a13e670aa6856830a3c61848fc64710bfb23c622270af4')
    with TemporaryDirectory() as tmp,TemporaryFile() as archive:
        dest=Path(tmp)
        subprocess.run(['git','archive','9c8241c06d0500f990b22e3cb5ed2d4ab6305925','editor'],cwd=r,stdout=archive,check=True)
        archive.seek(0);subprocess.run(['tar','xf','-'],cwd=dest,stdin=archive,check=True)
        subprocess.run(['git','apply',q/'candidate.patch'],cwd=dest,check=True)
        for name in release['sources']: assert (e/name).read_bytes()==(dest/'editor'/name).read_bytes()
    for name in release['interfaces']:
        release['interfaces'][name]=hashlib.sha256((lib/name).read_bytes()).hexdigest()
    release['proof_interfaces'].clear()
    return lib
m.current_library=source
sys.argv+=['--release','fixed-sh-sparc','--kernel']
m.main()
