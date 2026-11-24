"""Choose which original section the named reader encounters first."""
from pathlib import Path
import sys,struct

def named_control(src: bytes, target: bytes) -> bytes:
    b=bytearray(src)
    assert b[4:6]==bytes((2,1))
    sh=struct.unpack_from("<Q",b,40)[0]
    ents,names=struct.unpack_from("<HH",b,58)[0],struct.unpack_from("<H",b,62)[0]
    start,size=struct.unpack_from("<QQ",b,sh+names*ents+24)
    table=b[start:start+size]
    target_index=table.index(target+b"\0")
    struct.pack_into("<I",b,sh+ents,target_index)
    return bytes(b)

if __name__=="__main__":
    for arg in sys.argv[1:]:
        d=Path(arg); data=(d/"mid.so").read_bytes()
        for mode,target in [("duplicate",b".dynamic"),("unrelated",b".text")]:
            (d/(mode+".so")).write_bytes(named_control(data,target))
