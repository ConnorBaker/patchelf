"""Inject two LOAD rows into this parser-level PHT election discriminator."""
from pathlib import Path
import struct
import sys

def build(source):
    b=bytearray(source)
    ph=struct.unpack_from('<Q',b,32)[0]
    stride,count=struct.unpack_from('<HH',b,54)
    assert (stride,count) == (56,2)
    struct.pack_into('<H',b,56,4)
    for i,(va,file,mem) in enumerate([(0x401000,1,1),(0x402000,0,0)],2):
        struct.pack_into('<IIQQQQQQ',b,ph+i*stride,1,0,0x1000,va,va,file,mem,4096)
    return b

if __name__=='__main__':
    Path(sys.argv[2]).write_bytes(build(Path(sys.argv[1]).read_bytes()))
