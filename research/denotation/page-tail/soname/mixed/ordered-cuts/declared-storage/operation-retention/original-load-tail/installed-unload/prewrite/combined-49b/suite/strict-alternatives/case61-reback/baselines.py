"""Re-run the exact /x file operation on a hash-bound native product and the two earlier VM parents."""
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import gzip
HERE=Path(__file__).resolve().parent
def main(sdk,b64,d632,archive):
    expected=json.loads((HERE.parents[1]/"archive.json").read_text())
    sha=lambda b: hashlib.sha256(b).hexdigest()
    assert sha(archive.read_bytes())==expected["compressed"]
    with tempfile.TemporaryDirectory(prefix="case61-baseline-") as d:
        tmp=Path(d); native=tmp/"e3"; entry=tmp/"Entry.lean"; entry.write_text("import Patchelf.Main\n")
        with native.open("wb") as f: sp.run(["zstd","-qdc",archive],stdout=f,check=True)
        assert sha(native.read_bytes())==expected["native"]; native.chmod(0o755)
        src=tmp/"src"; dest=tmp/"out"
        b=gzip.decompress((HERE.parents[1]/"61-cli-program-roles.elf.gz").read_bytes()); src.write_bytes(b)
        rows={}
        for tag,tool,extra in [("e3",[native],{}),("b64",[sdk/"lean","--run",entry],dict(LEAN_PATH=str(b64))),
              ("d632",[sdk/"lean","--run",entry],dict(LEAN_PATH=str(d632)))]:
            dest.write_bytes(b"sentinel"); r=sp.run([*tool,"--set-rpath","/x","--output",dest,src],env=dict(os.environ,**extra),capture_output=True,text=True)
            rows[tag]=dict(code=r.returncode,diagnostic=r.stderr.strip(),sha256=sha(dest.read_bytes()),keptSentinel=dest.read_bytes()==b"sentinel")
            assert src.read_bytes()==b
            assert r.returncode and rows[tag]["keptSentinel"],(tag,rows[tag])
        return rows
if __name__=="__main__": print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))
