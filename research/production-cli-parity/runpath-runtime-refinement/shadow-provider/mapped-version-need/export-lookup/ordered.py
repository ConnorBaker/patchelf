"""Compare the first definition found when the union of reachable symbols stays fixed."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for arg in ("editor","qemu","sysroot"):
    p.add_argument(arg, type=Path)
a = p.parse_args()
def digest(data):
    return hashlib.sha256(data).hexdigest()

def fixture(src, different):
    data = bytearray(src)
    def put(offset, value):
        struct.pack_into("<I",data,offset,value)
    put(0x2f90,24)            # Disable GNU hashing on this relocation-free DSO.
    put(0x2f8c,0x2ed4)        # Runtime SysV table, separate from the section.
    put(0x2fa4,0x300)         # Complete 41-row symbol and version tables.
    put(0x2fcc,0x700)
    put(52+16,0x900)
    put(52+20,0x900)
    data[0x300:0x300+16*41] = bytes(16*41)
    data[0x700:0x700+2*41] = bytes(2*41)
    for ordinal in (14,31):
        pos = 0x300+16*ordinal
        data[pos:pos+16] = data[0x14c+3*16:0x14c+4*16]
        struct.pack_into("<H",data,0x700+2*ordinal,14)
    if different:
        put(0x300+16*31+4,0x1006)  # Second existing constant-returning function.
    for off, value in ((0x2ed4,2),(0x2ed8,41),(0x2edc,40),(0x2ee0,31),
                       (0x2ee4+14*4,0),(0x2ee4+31*4,14)):
        put(off,value)
    assert struct.unpack_from("<I",data,0x2ee4+40*4)[0] == 14
    return data

def observe(work,path):
    data = path.read_bytes()
    word = lambda off: struct.unpack_from("<I",data,off)[0]
    table = word(0x2f8c)
    buckets = word(table)
    chains = table+8+4*buckets
    routes = []
    for i in range(buckets):
        n = word(table+8+4*i)
        route = []
        while n:
            assert n < 41 and n not in route
            route.append(n)
            n = word(chains+4*n)
        routes.append(route)
    guest = {}
    for v in ("V1","V2"):
        r = subprocess.run([a.qemu,"-L",a.sysroot,"-E","LD_LIBRARY_PATH="+str(work),
                            work/"driver",path,"answer",v],capture_output=True,
                           env={"LC_ALL":"C","PATH":"/usr/bin:/bin"},timeout=15)
        guest[v] = r.returncode
    syms = word(0x2fa4)
    versions = word(0x2fcc)
    code = word(0x2f84)
    return dict(needed=data[0x19c+code:data.index(0,0x19c+code)].decode(),
                routes=routes, reachable=sorted({i for route in routes for i in route}),
                symbols=digest(data[syms:syms+16*41]), versions=digest(data[versions:versions+2*41]),
                guest=guest, file=digest(data))

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    with tarfile.open(Path(__file__).with_name("world.tar.gz")) as archive:
        archive.extractall(work,filter="data")
    shutil.copy2(work/"old.so",work/"V2")
    cases = {}
    for distinct in (False,True):
        src = work/"source.so"
        src.write_bytes(fixture((work/"safe2.so").read_bytes(),distinct))
        before = observe(work,src)
        assert before["routes"] == [[40,14],[31,14]] and before["guest"] == {"V1":35,"V2":92}
        target = work/"edited.so"
        target.write_bytes(b"sentinel")
        r = subprocess.run([a.editor,"--replace-needed","old.so","V2","--output",target,src],
                           capture_output=True,timeout=20)
        entry = dict(before=before,status=r.returncode,diagnostic=r.stderr.decode().strip())
        if r.returncode==0:
            entry["after"] = observe(work,target)
        else:
            assert target.read_bytes()==b"sentinel"
        # Two explicit solutions for this file; each keeps the old hash walks.
        for placement in ("spelling","separate-hash"):
            data = bytearray(src.read_bytes())
            if placement == "spelling":
                assert data[0x1aa:0x1b1] == b"old.so\0"
                data[0x1aa:0x1ad] = b"V2\0"
            else:
                start = 0x2ed4
                extent = 4*(2+2+41)
                assert data[0x800:0x800+extent] == bytes(extent)
                data[0x800:0x800+extent] = data[start:start+extent]
                struct.pack_into("<I",data,0x2f8c,0x800)
                struct.pack_into("<I",data,0x2f84,31)
            witness = work/(placement+".so")
            witness.write_bytes(data)
            entry[placement] = observe(work,witness)
            assert entry[placement]["needed"]=="V2"
            assert all(entry[placement][k]==before[k] for k in ("routes","guest","symbols","versions"))
        assert digest(src.read_bytes())==before["file"]
        cases["distinct" if distinct else "same"] = entry
    print(json.dumps(dict(editor=digest(a.editor.read_bytes()),cases=cases),indent=2))
