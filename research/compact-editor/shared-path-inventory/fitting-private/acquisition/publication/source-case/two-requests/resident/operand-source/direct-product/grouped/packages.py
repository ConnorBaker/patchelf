"""Check the returned writes on freshly linked packages against a built grouped editor."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
resident = here.parents[2]
packages = runpy.run_path(str(resident / 'independent.py'))
editor = Path(sys.argv[1]).resolve()
native = editor / '.lake/build/bin/patchelf'
assert hashlib.sha256(native.read_bytes()).hexdigest() == json.loads((here / 'release.json').read_text())['editor_sha256']

with TemporaryDirectory(prefix='patchelf-grouped-packages-') as tmp:
    work = Path(tmp)
    for name, src in packages['prepare'](work):
        out = work / (name + '.out')
        assert packages['probe'](src).stdout == '31 107\n'
        subprocess.run([native, '--replace-needed', 'source-data.so', 'otherABI.so', '--output', out, src], check=True)
        assert packages['probe'](out).stdout == '79 107\n'
    env = dict(os.environ, PKG_LAW_INPUTS=str(work))
    subprocess.run(['lake', 'env', 'lean', str(resident / 'operand-source/Return.lean')],
                   cwd=editor / 'proofs', env=env, check=True)
    probe = work / 'Absent.lean'
    probe.write_text('''import SourceFile
#eval show IO Unit from do
  let dir := (← IO.getEnv "PKG_LAW_INPUTS").get!
  for name in ["bfd", "bfd-stripped", "gold", "gold-stripped"] do
    let src ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".so")
    unless (Resident.certifiedWrites src "source-data.so" "absent-name.so").isNone do
      throw <| IO.userError name
''')
    subprocess.run(['lake', 'env', 'lean', str(probe)], cwd=editor / 'proofs', env=env, check=True)
