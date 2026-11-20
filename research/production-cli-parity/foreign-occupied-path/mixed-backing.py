"""Exercise the LOAD prefix and zero-fill boundary independently of SHT_NOBITS."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--fixture",required=True,type=Path)
p.add_argument("--candidate",required=True,type=Path)
a=p.parse_args()
src=a.fixture.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
exe=a.candidate.resolve()
rows=[]
with tempfile.TemporaryDirectory() as work:
    for name,addr,size,status in [("mixed",0x1fe48,256,1),("file-changed",0x1fe48,8,1),
                                   ("file-stable",0x1ff00,8,0),("zero-fill",0x1ff08,8,1)]:
        body=bytearray(src)
        def set_(pos,width,val):
            body[pos:pos+width]=val.to_bytes(width,"big")
        set_(64+3*56+40,8,0x2000)
        section=0x101a8+11*64
        for off,width,val in [(4,4,8),(8,8,3),(16,8,addr),(32,8,size)]:
            set_(section+off,width,val)
        symbol=0xff20+19*24
        for off,width,val in [(4,1,0x11),(6,2,11),(8,8,addr),(16,8,size)]:
            set_(symbol+off,width,val)
        body[0x380:0x390]=bytes.fromhex("3c8c0002e864fac83800000144000002")
        s=Path(work)/"in";out=Path(work)/"out"
        s.write_bytes(body)
        out.unlink(missing_ok=True)
        run=subprocess.run([exe,"--add-rpath","x","--output",out,s],capture_output=True)
        assert s.read_bytes()==body and run.returncode==status,(name,run.stderr)
        assert out.exists()==(status==0)
        rows.append(dict(case=name,source=sha(body),status=run.returncode,stderr=run.stderr.decode().strip(),
                         output=sha(out.read_bytes()) if out.exists() else None))
assert rows[0]["source"]=="cb939293204b033bd7278c900d59530612a77670cdf748701271a143f6e4a109"
print(json.dumps(rows,indent=2))
