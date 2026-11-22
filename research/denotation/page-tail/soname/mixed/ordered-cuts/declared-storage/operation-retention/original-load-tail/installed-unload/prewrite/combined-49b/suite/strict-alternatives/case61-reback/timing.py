"""Coarse complete-process costs; each run starts a new Lean VM."""
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

def measure(sdk,src,old,new):
    with tempfile.TemporaryDirectory(prefix="reback-time-") as d:
        tmp=Path(d); main=tmp/"Entry.lean"; main.write_text("import Patchelf.Main\n")
        rows={"d632":[],"dc100":[]}
        for _ in range(3):
            for name,prefix in [("d632",old),("dc100",new)]:
                dest=tmp/"result"; dest.write_bytes(b"sentinel")
                report=tmp/"cost"
                r=sp.run(["/usr/bin/time","-o",report,"-f","%e %M",sdk/"lean","--run",main,
                    "--set-rpath","/x","--output",dest,src],env=dict(os.environ,LEAN_PATH=str(prefix)),capture_output=True)
                assert (r.returncode==0)==(name=="dc100")
                assert (dest.read_bytes()==b"sentinel")==bool(r.returncode)
                secs,kib=report.read_text().splitlines()[-1].split()
                rows[name].append([float(secs),int(kib)])
        return rows
if __name__=="__main__":print(json.dumps(measure(*map(Path,sys.argv[1:])),indent=2))
