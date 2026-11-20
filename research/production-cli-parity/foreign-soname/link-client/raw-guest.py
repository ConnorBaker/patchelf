"""Check the loaded object's name with distinct raw POSIX argv and valid UTF-8."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for name in ("library","editor","upstream","client","qemu","glibc","work"):
    p.add_argument("--"+name,type=Path,required=True)
a=p.parse_args()
a.work.mkdir()
rows={}
for editor in (a.editor,a.upstream):
    sha=hashlib.sha256(editor.read_bytes()).hexdigest()
    cases={}
    rows[sha]=cases
    for name in (b"lib\xff.so",b"lib\xef\xbf\xbd.so"):
        out=a.work/(sha[:8]+name.hex())
        proc=subprocess.run([editor,"--set-soname",name,"--output",out,a.library],capture_output=True)
        result={"edit":proc.returncode,"stderr":proc.stderr.hex()}
        if proc.returncode==0:
            result["sha256"]=hashlib.sha256(out.read_bytes()).hexdigest()
            for query in (b"lib\xff.so",b"lib\xef\xbf\xbd.so"):
                r=subprocess.run([a.qemu,a.glibc/"ld-linux-armhf.so.3","--library-path",
                                  a.glibc,a.client,out,query],capture_output=True)
                result[query.hex()]={"status":r.returncode,"version":r.stdout.decode("ascii")}
        cases[name.hex()]=result
print(json.dumps(rows,indent=2))
