"""Rebuild the occurrence reader, check the public proof graph, and replay package contracts."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'version-count'))
from packages import native_sha

builder = runpy.run_path(str(here.parent/'version-count/replay.py'))
inventory = runpy.run_path(str(here.parent/'version-release/ordinary.py'))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,help='copy the verified native to PATH after all checks')
args = parser.parse_args()
with tempfile.TemporaryDirectory(prefix='patchelf-occurrence-replay-') as tmp:
    work = Path(tmp)
    patch = here/'occurrences.patch'
    tool = builder['check'](work,patch,native_sha)
    measured = inventory['costs'](work,patch,6)
    assert measured == json.loads((here/'cost.json').read_text())
    subprocess.run([sys.executable,'-B',here/'packages.py',tool],check=True)
    if args.output:
        shutil.copy2(tool,args.output)
