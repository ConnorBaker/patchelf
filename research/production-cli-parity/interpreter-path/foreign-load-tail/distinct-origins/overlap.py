from pathlib import Path
import struct
def lift(d):
    """Install the independently retained watcher row on the ordinary source's real growth output."""
    p=52+10*32
    for k in ['overlap-zero','overlap-live']:
        orig=(d/k).read_bytes();out=bytearray((d/'source.out').read_bytes())
        out[p:p+32]=orig[p:p+32]
        off,va=struct.unpack_from('<II',orig,p+4)
        assert va==0x400000+off
        result=orig[off],out[off]
        (d/(k+'.witness')).write_bytes(out)
        yield k,result
