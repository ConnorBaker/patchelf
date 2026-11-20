"""Exercise external versioned symbol lookup with either runtime hash route."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("editor", "qemu", "sysroot"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
def sha(data):
    return hashlib.sha256(data).hexdigest()

def select_sysv(data, empty):
    # Work from the generated fixture's program headers. Its mapped segments
    # and nominal coordinates agree at these two tables.
    word = lambda pos: struct.unpack_from("<I", data, pos)[0]
    phoff = word(28)
    size, count = struct.unpack_from("<HH", data, 42)
    segments = [struct.unpack_from("<8I", data, phoff+i*size) for i in range(count)]
    dynamic, = [p for p in segments if p[0] == 2]
    rows = {word(pos): pos for pos in range(dynamic[1], dynamic[1]+dynamic[4], 8)}
    assert 24 not in rows and 0x6ffffef5 in rows and 4 in rows
    struct.pack_into("<I", data, rows[0x6ffffef5], 24)
    addr = word(rows[4]+4)
    owner, = [p for p in segments if p[0] == 1 and p[2] <= addr < p[2]+p[4]]
    start = owner[1]+addr-owner[2]
    count = word(start)
    assert word(start+4) == 2
    if empty:
        data[start+8:start+8+4*count] = bytes(4*count)

def lookup(work, lib):
    result = {}
    for version in ("V1", "V2"):
        guest = subprocess.run([args.qemu, "-L", args.sysroot, "-E", "LD_LIBRARY_PATH="+str(work),
                                work/"driver", lib, "answer", version], capture_output=True,
                               env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, timeout=20)
        result[version] = [guest.returncode, (guest.stdout+guest.stderr).decode().strip().replace(str(lib), "$LIB")]
    return result

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    with tarfile.open(Path(__file__).with_name("world.tar.gz")) as archive:
        archive.extractall(work, filter="data")
    shutil.copy2(work/"old.so", work/"V2")
    cases = {}
    for case in ("alias2", "safe2", "alias4", "sysv-only", "sysv-empty"):
        path = work/(case+".so")
        if case.startswith("sysv"):
            data = bytearray((work/"alias2.so").read_bytes())
            select_sysv(data, case=="sysv-empty")
            path.write_bytes(data)
        original = path.read_bytes()
        target = work/(case+"-edited.so")
        target.write_bytes(b"sentinel")
        call = subprocess.run([args.editor, "--replace-needed", "old.so", "V2", "--output", target, path],
                              capture_output=True, timeout=20)
        cases[case] = dict(before=lookup(work,path), source=sha(original), status=call.returncode,
                           after=lookup(work,target) if call.returncode==0 else call.stderr.decode().strip(),
                           emitted=sha(target.read_bytes()))
        assert path.read_bytes()==original and (call.returncode==0 or target.read_bytes()==b"sentinel")
    print(json.dumps(dict(editor=sha(args.editor.read_bytes()), cases=cases), indent=2))
