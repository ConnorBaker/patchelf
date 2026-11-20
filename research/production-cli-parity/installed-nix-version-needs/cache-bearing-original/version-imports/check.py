"""Rebuild the local proof leaves against a prepared f8 project/research parent."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
order = ["CacheVirtualRead", "ErasedVersionSections", "CacheImportLocal",
         "CacheImportRole", "ImportReadBatch", "CacheNeed", "VersionPairs", "VersionEnrollment",
         "InitialVersion", "SourceVersionReadings"]
parents = os.environ["LEAN_PATH"]
with TemporaryDirectory(prefix="cache-version-check-") as temporary:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([temporary, parents]))
    def lean(*args):
        subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=source,
                       env=env, check=True)
    for name in order:
        lean("-o", str(Path(temporary, name + ".olean")), name + ".lean")
    subprocess.run(["leanchecker", "SourceVersionReadings"],
                   cwd=source, env=env, check=True)
    for cached in sys.argv[1:]:
        lean("--run", "controls/SourceCases.lean", str(Path(cached).resolve()))
