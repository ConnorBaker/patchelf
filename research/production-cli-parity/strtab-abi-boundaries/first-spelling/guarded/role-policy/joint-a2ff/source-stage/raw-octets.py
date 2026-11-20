"""Exercise all non-NUL single-byte argv spellings, path reads and native entry."""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

tool, source = map(Path,sys.argv[1:])
def run(*args):
    return subprocess.run([os.fsencode(x) for x in args], capture_output=True)

report={"source":hashlib.sha256(source.read_bytes()).hexdigest(),"tool":hashlib.sha256(tool.read_bytes()).hexdigest(),"modes":[]}
with tempfile.TemporaryDirectory() as scratch:
    out=Path(scratch)/"new"
    for force in (False, True):
        hashes=hashlib.sha256()
        failures=[]
        for i in range(1,256):
            text=bytes([i])
            if out.exists():
                out.unlink()
            write=run(tool,*(["--force-rpath"] if force else []),"--set-rpath",text,"--output",out,source)
            if write.returncode!=0:
                failures.append((i,"write",write.stderr.hex()));continue
            read=run(tool,"--print-rpath",out)
            guest=run(out)
            if read.stdout!=text+b"\n" or read.returncode!=0 or guest.returncode!=37:
                failures.append((i,"read/exec",read.returncode,read.stdout.hex(),guest.returncode));continue
            hashes.update(hashlib.sha256(out.read_bytes()).digest())
        report["modes"].append({"tag":15 if force else 29,"successes":255-len(failures),
            "failures":failures,"concatenated_output_hashes_sha256":hashes.hexdigest()})
print(json.dumps(report,indent=2))
