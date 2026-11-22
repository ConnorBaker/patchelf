"""Rebuild two section- and process-observable DYNAMIC cut witnesses from case 77."""
import hashlib
import struct
import tarfile
from pathlib import Path
def make(dest: Path):
    with tarfile.open(Path(__file__).resolve().parents[1]/'fixtures.tar.gz') as t:
        original=t.extractfile('base').read()
    assert hashlib.sha256(original).hexdigest()=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
    common=bytearray(original)
    dynamic=0x198
    assert struct.unpack_from('<4Q',common,dynamic+16)==(16,0,15,29)
    # The SYMBOLIC tag selects flag semantics; set its otherwise unused value
    # to the numerical RPATH index. The two candidate cuts now differ as object bytes.
    struct.pack_into('<4Q',common,dynamic+16,15,29,16,29)
    result={}
    for name,cell in [('trailing',dynamic+24),('in-place',dynamic+32),('unwatched',None)]:
        out=bytearray(common)
        if cell is not None:
            # Keep e_entry and .bss.sampled. Register the existing exported _start
            # name as a one-byte object over one allocated .dynamic byte.
            symbol=0xf0+24
            out[symbol+4]=17
            struct.pack_into('<HQQ',out,symbol+6,8,0x400000+cell,1)
        path=dest/name
        path.write_bytes(out)
        result[name]=path
    return result
if __name__=='__main__':
    import sys
    make(Path(sys.argv[1]))
