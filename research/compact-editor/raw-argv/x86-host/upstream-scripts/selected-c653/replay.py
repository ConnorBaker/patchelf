#!/usr/bin/env python3
"""Build the selected x86 command and boot the previous complete stock profile.

Pass the distribution payload directory and a new output directory. Supply the
tool variables documented by selected-1707/replay.sh.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile
repo = Path(subprocess.check_output(['git','rev-parse','--show-toplevel'], cwd=Path(__file__).resolve().parent, text=True).strip())
baseline = repo/'research/compact-editor/raw-argv/x86-host/upstream-scripts/selected-1707'
payload, output = (Path(s).resolve() for s in sys.argv[1:3])
revision = sys.argv[3] if len(sys.argv) == 4 else "c653274db5ad91c123de0bff535945066ad2c82b"
revision = subprocess.check_output(["git", "-C", repo, "rev-parse", "--verify", revision + "^{commit}"], text=True).strip()
assert (payload/'probe.sh').is_file()
output.mkdir(parents=True, exist_ok=True)
source = (baseline/'replay.sh').read_text()
def replace(old, new):
    global source
    assert source.count(old) == 1, old
    source = source.replace(old, new)
replace('here=$(cd "$(dirname "$0")" && pwd)', 'here="$X86_STOCK_BASELINE"')
replace('1707d35e2c99a62d6bb8ca019fb0d80d106abc74',revision)
replace('chmod +x vm/{init,specific.sh}', '''cp -a "$X86_DISTRIBUTION" vm/distribution
cp "$X86_STOCK_HASHES" vm/stock.sha256
patch vm/init "$X86_PACKET"/guest-extra.patch
chmod +x vm/{init,specific.sh} vm/distribution/probe.sh
sha256sum vm/src/{lean,cpp} product/editor/.lake/build/bin/patchelf > "$X86_RESULTS"/built.sha256''')
replace('python3 - "$here/results.json.gz"', '''gzip -n -c guest.log > "$X86_RESULTS"/guest.log.gz
grep -q '^STOCK_ORIGINAL_FILES 105 checked' guest.log
grep -q '^DISTRIBUTION_PACKAGE_END 0' guest.log
python3 - "$here/results.json.gz"''')
env = dict(os.environ, X86_STOCK_BASELINE=str(baseline), X86_DISTRIBUTION=str(payload), X86_RESULTS=str(output), X86_PACKET=str(Path(__file__).resolve().parent))
with tempfile.TemporaryDirectory() as tmp:
    names = subprocess.check_output(['git','-C',repo,'ls-tree','-rz','2b4b49d36','tests']).split(b'\0')
    rows = []
    for entry in filter(None,names):
        metadata, name = entry.split(b'\t')
        mode, _, blob = metadata.split()
        assert mode in [b'100644', b'100755']
        data = subprocess.check_output(['git','-C',repo,'cat-file','blob',blob])
        rows.append(hashlib.sha256(data).hexdigest()+'  /'+name.decode())
    assert len(rows) == 105
    inputs=Path(tmp)/'stock.sha256'; inputs.write_text('\n'.join(rows)+'\n')
    env['X86_STOCK_HASHES']=str(inputs)
    script=Path(tmp)/'replay.sh'; script.write_text(source)
    subprocess.run(['bash',script], env=env, check=True)
