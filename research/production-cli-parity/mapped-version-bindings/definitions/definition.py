"""Pair a retained defined symbol with a dependency edit at its version-name index."""
import contextlib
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
parser.add_argument("--linked",action="store_true",help="Also load this DSO through a versioned PLT reference at process startup")
parser.add_argument("--out", type=Path, help="Keep generated immutable inputs and distinct targets in a fresh directory")
args = parser.parse_args()
def digest(data):
    return hashlib.sha256(data).hexdigest()

def elf_hash(text):
    result = 0
    for byte in text:
        result = (result << 4) + byte
        high = result & 0xf0000000
        result = (result ^ (high >> 24)) & ~high
    return result

def observe(work, path):
    data = path.read_bytes()
    word = lambda off: struct.unpack_from("<I", data, off)[0]
    half = lambda off: struct.unpack_from("<H", data, off)[0]
    def string(index):
        return data[0x19c+index:data.index(0,0x19c+index)].decode()
    # These mapped addresses equal their file offsets in the original test DSO.
    table = word(0x2fbc)
    assert table in (0x1c8,0x300)
    record = table + word(table+16)
    aux = record + word(record+12)
    symbol_index = half(word(0x2fcc)+2*3)
    assert symbol_index == half(record+4) == 14
    result = {}
    for version in ("old.so","V1","V2"):
        lookup = subprocess.run([args.qemu, "-L", args.sysroot, "-E", "LD_LIBRARY_PATH="+str(work),
                                 work/"driver", path, "answer", version],capture_output=True,
                                env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},timeout=15)
        result[version] = lookup.returncode
    observation = dict(needed=string(word(0x2f84)), definition=string(word(aux)), version_hash=word(record+8),
                       symbol_version_index=symbol_index, lookup=result, file=digest(data))
    if args.linked:
        shutil.copy2(path,work/"new.so")
        bindings = {}
        for mode in ("lazy","now"):
            command = [args.qemu,"-L",args.sysroot,"-E","LD_LIBRARY_PATH="+str(work)]
            if mode == "now":
                command += ["-E","LD_BIND_NOW=1"]
            run = subprocess.run(command+[work/"caller"],capture_output=True,
                                 env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},timeout=15)
            bindings[mode] = [run.returncode,run.stderr.decode().replace(str(work),"$DIR").strip()]
        observation["linked"] = bindings
    return observation

if args.out:
    args.out.mkdir()
with (contextlib.nullcontext(args.out) if args.out else tempfile.TemporaryDirectory()) as tmp:
    work = Path(tmp)
    with tarfile.open(Path(__file__).with_name("world.tar.gz")) as archive:
        archive.extractall(work, filter="data")
    if args.linked:
        with tarfile.open(Path(__file__).with_name("linked-caller.tar.gz")) as archive:
            archive.extractall(work,filter="data")
    shutil.copy2(work/"old.so",work/"V2")
    cases = {}
    for mode in ("disjoint","shared","independent-runtime"):
        data = bytearray((work/"safe2.so").read_bytes())
        def put(offset, val):
            struct.pack_into("<I", data, offset, val)
        shoff = struct.unpack_from("<I", data, 32)[0]
        for sec, extent in ((3,80),(5,10)):
            put(shoff+sec*40+20,extent)
        put(0xf8,5)
        base = 0x1c8
        if mode == "independent-runtime":
            data[0x300:0x35c] = data[base:base+0x5c]
            base = 0x300
            put(0x2fbc,base)
        record = base+0x1c
        put(record+8,elf_hash(b"old.so"))
        put(record+20,14)
        if mode != "disjoint":
            put(record+12,0x2f84-record)
        src = work/(mode+".so")
        src.write_bytes(data)
        before = observe(work,src)
        assert before["needed"]==before["definition"]=="old.so"
        assert list(before["lookup"].values())==[35,92,92]
        target = work/(mode+"-out.so")
        target.write_bytes(b"sentinel")
        run = subprocess.run([args.editor,"--replace-needed","old.so","V2","--output",target,src],
                             capture_output=True,timeout=20)
        row = dict(before=before, status=run.returncode, diagnostic=run.stderr.decode().strip())
        if run.returncode == 0:
            row["after"] = observe(work,target)
        else:
            assert target.read_bytes()==b"sentinel"
        # A constructive target can select the already present identical auxiliary.
        witness = bytearray(data)
        struct.pack_into("<I",witness,0x2f84,31)
        struct.pack_into("<I",witness,record+12,20)
        alternate = work/(mode+"-witness.so")
        alternate.write_bytes(witness)
        row["witness"] = observe(work,alternate)
        assert row["witness"]["needed"]=="V2" and row["witness"]["lookup"]==before["lookup"]
        assert src.read_bytes()==data
        cases[mode]=row
    print(json.dumps(dict(editor=digest(args.editor.read_bytes()),cases=cases),indent=2))
