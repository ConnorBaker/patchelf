"""Elaborate the historical RUNPATH client with the supplied RC and compiled Mathlib."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sdk, mathlib = (Path(arg).resolve() for arg in sys.argv[1:])
lean = sdk / "bin/lean"
generic = ["SharedDefinitionEquiv","DependentDescription","ScalarDescription"]
elf = ["Field","ElfFoundation","Strings","Read","Elf","ElfLaws","Search","SearchPolicy"]
files = [f"new-design-probes/{name}.lean" for name in generic] + [f"denotation/{name}.lean" for name in elf]
record = {"compiler":subprocess.check_output([lean,"--version"],text=True).strip(),
          "mathlib":subprocess.check_output(["git","-C",mathlib,"rev-parse","HEAD"],text=True).strip(),
          "sha256":{}}
with TemporaryDirectory() as tmp, tarfile.open(here/"historical-sources.tar.gz") as archive:
    work = Path(tmp)
    roots = [work, mathlib/".lake/build/lib/lean", *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,roots)))
    for filename in [*files, "Package.lean"]:
        src = work / Path(filename).name
        source = (here/filename).read_bytes() if filename == "Package.lean" else archive.extractfile(filename).read()
        src.write_bytes(source)
        cmd = [lean,"-DwarningAsError=true","-R",work,"-o",src.with_suffix(".olean"),src]
        res = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if res.returncode:
            sys.exit(f"{filename}: {res.stdout}")
        record["sha256"][filename] = hashlib.sha256(source).hexdigest()
    record["kernel"] = res.stdout.splitlines()
print(json.dumps(record,indent=2))
