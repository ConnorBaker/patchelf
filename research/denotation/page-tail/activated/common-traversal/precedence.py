from pathlib import Path
import struct
def make(base):
    b=bytearray(base)
    old=b[64:176]
    pos=0x680
    struct.pack_into('<Q',b,32,pos)
    b[pos:pos+112]=old
    struct.pack_into('<Q',b,pos+32,len(b))
    struct.pack_into('<H',b,56,4)
    def load(i,va,n):
        struct.pack_into('<IIQQQQQQ',b,pos+i*56,1,0,0x1000,va,va,n,n,4096)
    load(2,0x401000,1)
    for off in range(408,648,16):
        if struct.unpack_from('<Q',b,off)[0]==5:
            struct.pack_into('<Q',b,off+8,0x900000)
    load(3,0x402000,0)
    single=bytes(b)
    load(3,0x401000,0)
    return single,bytes(b)
if __name__=='__main__':
    for f,b in zip(['first-role','first-election'],make(Path('original').read_bytes())): Path(f).write_bytes(b)
