"""Cross data ownership with the fitting of a changed path and a new provider."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("archive", "editor", "reference", "qemu", "sysroot"):
    parser.add_argument(name, type=Path)
parser.add_argument("--lean", nargs=2, type=Path, metavar=("LEAN","INTERFACES"))
args = parser.parse_args()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def symbols(data):
    header = struct.unpack_from("<16sHHIIIIIHHHHHH", data)
    sections = [struct.unpack_from("<10I", data, header[6] + i*header[-3]) for i in range(header[-2])]
    (table,) = (s for s in sections if s[1] == 2)
    owner = sections[table[6]]
    pool = data[owner[4]:owner[4]+owner[5]]
    names = []
    for pos in range(table[4], table[4]+table[5], table[9]):
        index, = struct.unpack_from("<I", data, pos)
        names.append(pool[index:pool.index(0,index)])
    return table, names

with tempfile.TemporaryDirectory() as scratch, tarfile.open(args.archive) as kit:
    work = Path(scratch)
    providers = work/"a"
    providers.mkdir()
    for key, lib in [("both.so","VER_2"),("old.so","libchoice.so")]:
        (providers/lib).write_bytes(kit.extractfile(key).read())
    original = kit.extractfile("one").read()
    assert sha(original) == "654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    assert original.count(b"$ORIGIN/a\0") == 2
    cases = []
    for level in range(3):
        occupied = level >= 1
        source = bytearray(original.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
        table, before = symbols(source)
        if occupied:
            struct.pack_into("<I",source,table[4]+6*table[9],31)
        if level == 2:
            struct.pack_into("<I",source,table[4]+5*table[9],8)
        _, before = symbols(source)
        assert before[7] == b"b" and before[6] == (b"XXXXXXXXX" if occupied else b"_edata")
        src = work/"src"
        src.write_bytes(source)
        renamed = work/"renamed"
        subprocess.run([args.editor,"--replace-needed","libchoice.so","VER_2","--output",renamed,src],check=True)
        base = renamed.read_bytes()
        assert struct.unpack_from("<II",base,0x6f84) == (10,64)
        assert struct.unpack_from("<II",base,0x6f5c) == (29,21)
        assert base[0x5008:0x5015] == b"libchoice.so\0"
        assert base[0x501f:0x5029] == b"XXXXXXXXX\0"
        for index in ((21,31,8,41) if level == 2 else (21,31,8)):
            data = bytearray(base)
            data[0x1000+29] = ord("a")
            data[0x5000+index:0x5000+index+10] = b"$ORIGIN/a\0"
            struct.pack_into("<I",data,0x6f60,index)
            out = work/"app"
            out.write_bytes(data)
            out.chmod(0o755)
            stem = work/f"occupied-{level}-index-{index}"
            stem.with_suffix(".src").write_bytes(source)
            stem.with_suffix(".out").write_bytes(data)
            cases.append(stem)
            seen = symbols(data)[1]
            changed = [i for i,(a,b) in enumerate(zip(before,seen,strict=True)) if a!=b]
            assert changed == ([7] if index==21 else [6] if occupied and index==31 else [5] if level==2 and index==8 else [])
            assert subprocess.check_output([args.reference,"--print-rpath",out]).strip() == b"$ORIGIN/a"
            assert subprocess.check_output([args.reference,"--print-needed",out]).splitlines() == [b"VER_2"]
            for eager in (False,True):
                run = subprocess.run([args.qemu,"-L",args.sysroot,*(["-E","LD_BIND_NOW=1"] if eager else []),out],
                                     env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True)
                assert run.returncode == 88, run.stderr
            print("occupied",level,"path-index",index,"changed-static",changed,"guest",88,"sha256",sha(data))

    if args.lean:
        lean, interfaces = args.lean
        result = subprocess.run([lean,Path(__file__).with_name("PathStorageReads.lean")],
                                env=dict(os.environ,LEAN_PATH=str(interfaces.resolve()),
                                         PATH_STORAGE_CASES="\n".join(map(str,cases))),
                                check=True,text=True,capture_output=True)
        assert result.stdout.splitlines() == [f"(some {case.name}): 2 mapped roles" for case in cases]
        print(result.stdout,end="")
