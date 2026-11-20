"""Read the raw SONAME from an actual native zlib through stdout and glibc handle lookup."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for name in ("library", "editor", "upstream", "work"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--cc", default="cc")
args = p.parse_args()
work = args.work.resolve()
work.mkdir()
client = work / "client"
subprocess.run([args.cc,"-Wall","-Wextra","-Werror",Path(__file__).with_name("lookup-native.c"),"-ldl","-o",client],check=True)
names = [b"lib\xff.so", b"lib\xef\xbf\xbd.so"]
cases = {}
for label, name, filename in [("raw",names[0],None),("unicode",names[1],None),
                              ("raw-path",names[0],b"n\xfe"),("nul-tail",names[0]+b"\0after",b"nul"),
                              ("empty",b"",b"empty")]:
    arg = name
    if filename is not None:
        path = os.fsencode(work) + b"/" + filename
        with open(path,"wb") as f:
            f.write(name)
        arg = b"@" + path
    row = {}
    for tool, exe in (("lean",args.editor),("upstream",args.upstream)):
        dst = work / (tool + "-" + label)
        r = subprocess.run([exe,"--set-soname",arg,"--output",dst,args.library],capture_output=True)
        result = dict(status=r.returncode,error=r.stderr.decode(errors="backslashreplace").replace(str(work),"WORK"))
        if r.returncode == 0:
            printed = subprocess.run([exe,"--print-soname",dst],capture_output=True,check=True)
            result["printed"] = printed.stdout.hex()
            probes = {}
            for query in names:
                guest = subprocess.run([client,dst,query],capture_output=True)
                probes[query.hex()] = dict(status=guest.returncode,version=guest.stdout.decode().strip())
            result["loaded"] = probes
        row[tool] = result
    cases[label] = row
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
print(json.dumps(dict(library=digest(args.library),editor=digest(args.editor),upstream=digest(args.upstream),
                      cases=cases),indent=2))
