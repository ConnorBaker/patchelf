"""A dependency and an exported object independently observe a DT_STRSZ update."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess
import sys

from table_extent import COMMAND, ENV, FRESH, OLD, READERS, fixture, link, run, tags, views


def live(file):
    code = ("import ctypes,sys; f=ctypes.CDLL(sys.argv[1]); "
            "print(f.call(),getattr(f,'old.so')(),ctypes.c_ubyte.in_dll(f,'x').value)")
    return tuple(map(int,run(sys.executable,"-c",code,file).stdout.split()))


def check(work):
    root, *_ = fixture(work,"A")
    (root/"box").write_bytes((root/"libnew.so").read_bytes())
    src = link(root,True,"x")
    raw = src.read_bytes()
    segments, sections = READERS["rows"](raw)
    fields, _, size, section, start, pool = READERS["roots"](raw,segments,sections)
    assert views(src)[-1] >= len(FRESH)+1
    dyn, = [p for _,p in segments if p[0] == 2]
    dyn_index, = [i for i,(_,s) in enumerate(sections) if s[1] == 6]
    rows = []
    for _,s in sections:
        if s[1] in (2,11):
            names = sections[s[6]][1]
            for at in range(s[4],s[4]+s[5],s[9]):
                index, = struct.unpack_from("<I",raw,at)
                if READERS["spelling"](raw,names[4]+index) == b"x":
                    rows.append(at)
    assert len(rows) == 2
    needed, = [at for tag,_,at in fields if tag == 1]
    oracle, output = root/"reference.so", root/"published.so"
    for offset in (0,1):
        source = bytearray(raw)
        for at in rows:
            # Same one-byte defined GLOBAL/OBJECT; its VA selects the low byte or its neighbor.
            struct.pack_into("<BBHQQ",source,at+4,0x11,0,dyn_index,dyn[3]+size-dyn[2]+offset,1)
        src.write_bytes(source)
        old_byte = source[size+offset]
        assert live(src) == (31,46,old_byte)
        candidate = bytearray(source)
        name = FRESH+b"\0"
        candidate[start+len(pool):start+len(pool)+len(name)] = name
        for at, value in [(size,len(pool)+len(name)),(section+32,len(pool)+len(name)),(needed,len(pool))]:
            struct.pack_into("<Q",candidate,at,value)
        oracle.write_bytes(candidate)
        observed = live(oracle)
        assert tags(oracle)[0] == [FRESH] and observed == (79,46,candidate[size+offset])
        assert (observed[2] == old_byte) == bool(offset)
        output.write_bytes(b"previous publication")
        result = subprocess.run([COMMAND,"--replace-needed",OLD,FRESH,"--output",output,src],env=ENV,capture_output=True)
        assert not result.stdout and src.read_bytes() == source
        if offset:
            assert result.returncode == 0 and tags(output)[0] == [FRESH] and live(output) == (79,46,old_byte)
        else:
            assert result.returncode == 1 and output.read_bytes() == b"previous publication"
        print("DT_STRSZ byte",offset,"source",old_byte,"oracle",observed,"command status",result.returncode)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-extent-object-") as tmp:
        check(Path(tmp))
