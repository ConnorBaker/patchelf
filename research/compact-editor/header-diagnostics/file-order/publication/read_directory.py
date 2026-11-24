"""Check host errno text on both a normal and a byte-only input filename."""
from pathlib import Path
import json, os, subprocess, sys
base=Path.cwd()
cases={}
for name in [b"existing-directory",b"existing-directory-\xff"]:
    os.makedirs(name,exist_ok=True)
    row={}
    alternatives=sys.argv[1:] or ["simple","tagged","system-native"]
    for tool in ("upstream/patchelf","selected",*alternatives):
        p=subprocess.run([base/tool,"--print-rpath",name],env={k:v for k,v in os.environ.items() if k!="PATCHELF_DEBUG"}|{"LC_ALL":"C"},capture_output=True)
        assert p.returncode==1 and not p.stdout
        reason=b"Is a directory" if tool in ("upstream/patchelf","system-native") else b"Illegal operation on a directory"
        assert p.stderr==b"patchelf: reading '"+name+b"': "+reason+b"\n", (tool,p.stderr)
        row[tool]=p.stderr.decode("utf8","backslashreplace")
    cases[os.fsdecode(name)]=row
print(json.dumps(cases,indent=2))
