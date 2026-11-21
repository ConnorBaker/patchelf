"""Compare a cache edit against independently re-elected static and dynamic object bytes."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("cached", "executable", "lean", "imports"):
    parser.add_argument(key, type=Path)
args = parser.parse_args()
base = args.cached.read_bytes()
assert hashlib.sha256(base).hexdigest() == "e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382"
assert base[4:6] == b"\x01\x01"
shoff, = struct.unpack_from("<I", base, 32)
entsize, count, strings = struct.unpack_from("<HHH", base, 46)
assert entsize == 40
rows = [struct.unpack_from("<10I", base, shoff+i*entsize) for i in range(count)]
names = {base[rows[strings][4]+s[0]:].split(b"\0",1)[0]: i for i,s in enumerate(rows)}
note = rows[names[b".note.nixos.ldcache"]]
owner = names[b".mdebug.abi32"]
assert rows[owner][5] == 0 and base[note[4]:note[4]+2] == bytes((6,0))
env = dict(os.environ, LEAN_PATH=str(args.imports.resolve()))


def read(path, table, symbol):
    cmd = [args.lean, "--run", Path(__file__).with_name("ObjectReader.lean").resolve(),
           path, str(table), str(symbol)]
    return [tuple(map(int,line.split())) for line in subprocess.check_output(cmd, env=env, text=True).splitlines()]


with tempfile.TemporaryDirectory() as scratch:
    src, dst = (Path(scratch)/f for f in ("package","delivered"))
    for label, symbol, binding in [(b".symtab",1,0),(b".dynsym",2,1)]:
        table = names[label]
        for displacement in (0,1):
            data = bytearray(base)
            address = note[3]+displacement
            # An allocated NOBITS declaration represents this same mapped address.
            for col, val in [(1,8),(2,2),(3,address),(5,1),(8,1)]:
                struct.pack_into("<I", data, shoff+owner*entsize+4*col, val)
            start = rows[table][4]+16*symbol
            struct.pack_into("<IIBBH", data, start+4, address,1,binding*16+1,0,owner)
            src.write_bytes(data)
            before = read(src,table,symbol)
            assert len(before) == 5 and all(b == (6 if displacement == 0 else 0) for _,b in before)
            for name in ("libfoo.so","missing"):
                dst.write_bytes(b"sentinel")
                run = subprocess.run([args.executable,"--remove-needed",name,"--output",dst,src],
                                     capture_output=True)
                assert src.read_bytes() == data
                refused = label == b".dynsym" and displacement == 0 and name == "libfoo.so"
                assert run.returncode == int(refused)
                if refused:
                    assert dst.read_bytes() == b"sentinel" and b"mapped version, symbol or object" in run.stderr
                    after = None
                else:
                    after = read(dst,table,symbol)
                    assert after == [(page, byte if name == "missing" else 0) for page, byte in before]
                    assert (dst.read_bytes() == data) == (name == "missing")
                print(label.decode(),displacement,name,run.returncode,before,after,run.stderr.decode().strip())
