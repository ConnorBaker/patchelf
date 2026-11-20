"""Compare actual loader memory and nominal NOBITS ownership in the growth path."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile
import json
from check import run_loader, sha

p=argparse.ArgumentParser(description=__doc__)
for opt in ("fixtures","candidate","qemu","loader","out"):
    p.add_argument("--"+opt,required=True,type=Path)
p.add_argument("--expect",choices=["refusal","conflict"],required=True)
a=p.parse_args()
a.out.mkdir(exist_ok=True,parents=True)
d=Path(tempfile.mkdtemp(dir=a.out.resolve()))
b=bytearray((a.fixtures/"main").read_bytes())
assert sha(b)=="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
# At _start, r12 points to entry; load the doubleword at 0x1fe48 and exit.
for i,w in enumerate((0x3c8c0002,0xe864fac8,0x38000001,0x44000002)):
    struct.pack_into(">I",b,0x380+i*4,w)
struct.pack_into(">Q",b,64+56*3+40,0x2000)
section=0x101a8+64*11
struct.pack_into(">I",b,section+4,8)
struct.pack_into(">QQ",b,section+8,3,0x1fe48)
struct.pack_into(">Q",b,section+32,0x100)
symbol=0xff20+19*24
name,=struct.unpack_from(">I",b,symbol)
struct.pack_into(">IBBHQQ",b,symbol,name,0x11,0,11,0x1fe48,0x100)
source=d/"mixed";source.write_bytes(b)
out=d/"dest";out.write_bytes(b"sentinel")
run=lambda path:run_loader(a.qemu,a.loader,a.fixtures.resolve(),path)
before=run(source)
assert before==190
cmd=subprocess.run([a.candidate,"--add-rpath","x","--output",out,source],capture_output=True,timeout=5)
r={"source":sha(b),"binary":sha(a.candidate.read_bytes()),"source_exit":before,"rc":cmd.returncode}
if a.expect=="conflict":
    assert cmd.returncode==0
    after=run(out)
    assert after==114
    r.update(output=sha(out.read_bytes()),target_exit=after)
else:
    assert cmd.returncode and out.read_bytes()==b"sentinel"
    r.update(diagnostic=cmd.stderr.decode().strip(),sentinel=True)
assert source.read_bytes()==b
print(json.dumps(r,indent=2))
