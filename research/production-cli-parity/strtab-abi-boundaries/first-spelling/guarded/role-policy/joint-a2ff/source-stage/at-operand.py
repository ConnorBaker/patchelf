import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

source=Path(sys.argv[1]).resolve()
report=[]
with tempfile.TemporaryDirectory() as scratch:
    run=Path(scratch)
    arg=run/"argument"
    arg.write_bytes(b"@")
    for tool in map(Path,sys.argv[2:]):
        for mode in ([],["--force-rpath"]):
            for label,operand in (("literal",b"@"),("file",b"@"+os.fsencode(arg))):
                out=run/"out"
                if out.exists():
                    out.unlink()
                def call(*args):
                    return subprocess.run([os.fsencode(x) for x in args],cwd=run,capture_output=True)
                written=call(tool,*mode,"--set-rpath",operand,"--output",out,source)
                report.append({"tool":tool.name,"tag":15 if mode else 29,"operand":label,"write":written.returncode,
                               "stderr":written.stderr.decode(),"printed":call(tool,"--print-rpath",out).stdout.hex() if written.returncode==0 else None,
                               "destination_created":out.exists(),"guest":call(out).returncode if written.returncode==0 else None})
print(json.dumps(report,indent=2))
