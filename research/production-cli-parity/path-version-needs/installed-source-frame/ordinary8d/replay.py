"""Use the tracked 5ca replay with the five actual 8d source revisions."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as scratch:
    base = Path(scratch)
    pkg = base/'ordinary5ca'
    shutil.copytree(here.parent/'ordinary5ca', pkg)
    for ancestor in ('ordinary055','055b','virtual','e24'):
        (base/ancestor).symlink_to(here.parent/ancestor, target_is_directory=True)
    shutil.copyfile(here/'source/ImportFrame.lean',pkg/'source/ImportFrame.lean')
    pins = json.loads((pkg/'sources.json').read_text()) | json.loads((here/'changed-pins.json').read_text())
    (pkg/'sources.json').write_text(json.dumps(pins))
    subprocess.run([sys.executable, pkg/'replay.py', *sys.argv[1:]], check=True)
