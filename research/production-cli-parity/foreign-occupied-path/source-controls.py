"""Recreate the registered aliases in the pinned big-endian source image."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fixture",type=Path,required=True)
parser.add_argument("--candidate",type=Path,required=True)
a=parser.parse_args()
exe=a.candidate.resolve()
src=a.fixture.read_bytes()
digest=lambda b:hashlib.sha256(b).hexdigest()
if digest(src)!="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74":
    raise ValueError("unexpected source fixture")
q=lambda v:v.to_bytes(8,"big")
d=lambda v:v.to_bytes(4,"big")
h=lambda v:v.to_bytes(2,"big")
def edited(changes):
    body=bytearray(src)
    body[0x2b8+12]=255
    for pos,raw in changes:
        body[pos:pos+len(raw)]=raw
    return bytes(body)
sh=0x101a8
def named_object():
    return [(sh+12*64+40,d(5))]+[(0xff20+24*i,d(189 if i==14 else 0)) for i in range(20)]
def version():
    section=sh+11*64
    return [(0x40+56*2+i,q(0x540)) for i in (32,40)]+[
        (section+4,d(0x6ffffffd)),(section+8,q(2)),(section+16,q(0x500)),(section+24,q(0x500)),
        (section+32,q(28)),(section+40,d(5)),(section+44,d(1)),(section+48,q(4)),(section+56,q(0)),
        (0x500,struct.pack(">HHHHIIIII",1,1,1,1,0,20,0,189,0)),
        (0xfde0+12*16,struct.pack(">QQQQ",0x6ffffffc,0x500,0x6ffffffd,1))]
def relocation():
    return [(0x40+56*2+i,q(0x418)) for i in (32,40)]+[
        (0x400,struct.pack(">QQq",0x1ff00,22,0x375)),
        (0xfde0+12*16,struct.pack(">QQQQQQQQ",7,0x400,8,24,9,24,0,0))]
def colliding_field(pos):
    return [(sh+11*64+24,q(pos)),(sh+11*64+32,q(8))]
sym=0xff20+14*24
original_dynamic=src[0xfde0:0xff00]
inputs=[[],named_object(),[(0xfde8,q(189))],[(sym+6,h(5)),(sym+8,q(0x375)),(sym+16,q(1))],
        version(),relocation(),colliding_field(sh+5*64+32),colliding_field(0xfe48),
        [(0x190,struct.pack(">IIQQQQQQ",1,4,0x500,0x30500,0x30500,0x120,0x120,0x10000)),
         (0x500,original_dynamic),(0x120+8,q(0x500)),(0x120+16,q(0x30500))],
        [(0xfe48,q(191))]]
records=json.loads(Path(__file__).with_name("source-controls.json").read_text())
with tempfile.TemporaryDirectory() as wd:
    for changes,record in zip(inputs,records,strict=True):
        raw=edited(changes)
        assert digest(raw)==record["source"],record
        srcfile=Path(wd)/"src"
        outfile=Path(wd)/"dst"
        srcfile.write_bytes(raw)
        outfile.unlink(missing_ok=True)
        r=subprocess.run([exe,"--add-rpath","tail","--output",outfile,srcfile],capture_output=True)
        assert r.returncode==record["status"] and r.stderr.decode().strip()==record["stderr"],record
        assert srcfile.read_bytes()==raw
        if r.returncode==0:
            assert digest(outfile.read_bytes())==record["output"]
        else:
            assert not outfile.exists()
        print(record["case"],r.returncode)
