"""Check the ordinary raw PPC64 append and count complete old path encodings."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import json
from check import sha
p=argparse.ArgumentParser(description=__doc__)
for opt in ("fixtures","baseline","candidate","upstream","out"):
    p.add_argument("--"+opt,required=True,type=Path)
a=p.parse_args()
a.out.mkdir(exist_ok=True,parents=True)
d=Path(tempfile.mkdtemp(dir=a.out.resolve()))
b=bytearray((a.fixtures/"main").read_bytes())
assert sha(b)=="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
b[708]=0xff
s=d/"source";s.write_bytes(b)
old=subprocess.check_output([a.upstream,"--print-rpath",s])[:-1]
new=old+b":tail"
r={"source":sha(b),"old":old.hex(),"rows":[]}
for kind,binary in (("previous",a.baseline),("candidate",a.candidate),("upstream",a.upstream)):
    for action,request in (("--add-rpath",b"tail"),("--set-rpath",new)):
        dest=d/"dest"
        dest.write_bytes(b"destination sentinel")
        proc=subprocess.run([binary,action,request,"--output",dest,s],capture_output=True)
        row={"kind":kind,"binary":sha(binary.read_bytes()),"action":action,"rc":proc.returncode}
        if kind=="previous":
            assert proc.returncode and dest.read_bytes()==b"destination sentinel"
            row.update(reason=proc.stderr.decode().strip())
        else:
            assert proc.returncode==0 and subprocess.check_output([a.upstream,"--print-rpath",dest])==new+b"\n"
            out=dest.read_bytes()
            row.update(output=sha(out),old_complete=out.count(old+b"\0"),new_complete=out.count(new+b"\0"))
        assert s.read_bytes()==b
        r["rows"].append(row)
print(json.dumps(r,indent=2))
