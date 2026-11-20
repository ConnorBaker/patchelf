"""Rebuild the shared-header comparison from the parent source archive and its changed files."""
import gzip
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
parent = here.parent
with tempfile.TemporaryDirectory(prefix="patchelf-header-input-") as tmp:
    bundle = Path(tmp)
    registry = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
    for name in ["cases.json","inputs.tar.xz","replay.py"]:
        shutil.copyfile(parent/name,bundle/name)
    shutil.copyfile(here/"bindings.json.gz",bundle/"bindings.json.gz")
    data = {}
    for packet in [parent/"sources.tar.gz",here/"changes.tar.gz"]:
        with tarfile.open(packet) as t:
            for n in t.getnames():
                data[n] = t.extractfile(n).read()
    with tarfile.open(bundle/"sources.tar.gz","w:gz") as t:
        for m in registry["order"]:
            n = m + ".lean"
            i = tarfile.TarInfo(n)
            i.size = len(data[n])
            t.addfile(i,io.BytesIO(data[n]))
    subprocess.run([sys.executable,bundle/"replay.py",*sys.argv[1:]],check=True)
    sdk = Path(sys.argv[2]).resolve()
    work = Path(sys.argv[3]).resolve()
    env = os.environ | {"PATH":str(sdk/"bin")+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(work/"lib")}
    subprocess.run([sdk/"bin/leanchecker","HeaderSharingLaw"],env=env,check=True)
