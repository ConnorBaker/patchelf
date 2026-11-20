"""Cold replay using the previous packet's exact source roster and temporary directory."""
import argparse, contextlib, io, runpy, subprocess, sys, tarfile, tempfile
from pathlib import Path
from unittest.mock import patch

p = argparse.ArgumentParser(description=__doc__)
for opt in ('repo', 'sdk'):
    p.add_argument('--' + opt, required=True, type=Path)
p.add_argument('--cli', type=Path)
a = p.parse_args()
here = Path(__file__).resolve().parent
archive = 'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/section-total-evidence.tar.gz'
blob = subprocess.check_output(['git', '-C', a.repo, 'show', '9e9ae5ff3:' + archive])
with tempfile.TemporaryDirectory(prefix='section-note-replay-') as tmp:
    w = Path(tmp)
    with tarfile.open(fileobj=io.BytesIO(blob)) as t:
        t.extractall(w, filter='data')
    entry = w / 'section-total-source/replay.py'
    argv = [str(entry), '--repo', str(a.repo.resolve()), '--sdk', str(a.sdk.resolve())]
    if a.cli:
        argv.extend(['--cli', str(a.cli.resolve())])
    with patch.object(sys, 'argv', argv), patch.object(tempfile, 'TemporaryDirectory', return_value=contextlib.nullcontext(tmp)):
        runpy.run_path(str(entry), run_name='__main__')
    subprocess.run([sys.executable, here / 'replay.py', *argv[1:5], '--base', w / 'base'], check=True)
