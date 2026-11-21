"""Solve the mapped name-window equations, then compare the ordinary i386 command."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("fixture","editor","qemu","loader"):
    parser.add_argument(key,type=Path)
args = parser.parse_args()

def spelling(pool,index):
    return pool[index:pool.index(0,index)+1]

with tempfile.TemporaryDirectory() as directory, tarfile.open(args.fixture) as kit:
    work = Path(directory)
    data = bytearray(kit.extractfile("one").read())
    assert sha256(data).hexdigest() == "654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    data = data.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
    def word(offset):
        return struct.unpack_from("<I",data,offset)[0]
    pos = word(32)
    stride,count = struct.unpack_from("<HH",data,46)
    sections = [struct.unpack_from("<10I",data,pos+i*stride) for i in range(count)]
    (static,) = (s for s in sections if s[1]==2)
    owner = sections[static[6]]
    assert owner[4]==0x5000 and word(0x6f84)==10
    for ordinal,index in [(6,31),(5,8),(4,42)]:
        struct.pack_into("<I",data,static[4]+ordinal*static[9],index)
    size = word(0x6f88)
    pool = data[owner[4]:owner[4]+size]
    live = {word(static[4]+i*static[9]) for i in range(static[5]//static[9])}
    # This package's active relocation uses symbol 1. Its original name must survive.
    assert word(0x5044)>>8 == 1 and word(0x6f7c)==6
    live.add(word(word(0x6f80)+16))
    # The two version auxiliaries keep their names. The provider changes to VER_2.
    live.update([word(0x55b8),word(0x55c8),pool.index(b"VER_2\0")])
    live = {i for i in live if i<size}  # remaining static names start beyond this writer's bounded pool
    assert live == {0,1,8,29,31,42,52,58}
    original = work/"original"
    original.write_bytes(data)
    original.chmod(0o755)
    (work/"root/lib").mkdir(parents=True)
    shutil.copyfile(args.loader,work/"root/lib/ld-linux.so.2")
    for name in ["a","b"]:
        (work/name).mkdir()
    for rel in ["VER_2","a/VER_2","b/VER_2"]:
        (work/rel).write_bytes(kit.extractfile("both.so").read())
    (work/"b/libchoice.so").write_bytes(kit.extractfile("old.so").read())
    def observe(file):
        return [subprocess.run([args.qemu.resolve(),"-L",work/"root",*option,file],cwd=work,
                               env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True).returncode
                for option in ([],["-E","LD_BIND_NOW=1"])]
    assert observe(original)==[35,35]
    for text in (b"$ORIGIN",b"$ORIGIN/",b"$ORIGIN/a",b"$ORIGIN/b",b"$ORIGIN/aa",b"b",b"a"):
        placements = []
        for i in range(1,len(pool)-len(text)):
            candidate = pool.copy()
            candidate[i:i+len(text)+1]=text+b"\0"
            if all(spelling(candidate,j)==spelling(pool,j) for j in live):
                placements.append(i)
        out = work/"app"
        out.write_bytes(b"sentinel")
        proc = subprocess.run([args.editor,"--set-rpath",text,"--replace-needed","libchoice.so",
                               "VER_2","--output",out,original],capture_output=True)
        assert original.read_bytes()==data and (proc.returncode==0)==bool(placements)
        if placements:
            index, = struct.unpack_from("<I",out.read_bytes(),0x6f60)
            assert index in placements
            assert subprocess.check_output([args.editor,"--print-rpath",out]).strip()==text
            out.chmod(0o755)
            assert observe(out)==[88,88]
            print(text.decode(),placements,"chosen",index,"guest",88)
        else:
            assert proc.returncode==1 and out.read_bytes()==b"sentinel"
            print(text.decode(),placements,"refused",proc.stderr.decode().strip())
