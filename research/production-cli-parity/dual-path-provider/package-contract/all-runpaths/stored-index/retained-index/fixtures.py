"""Reconstruct both ELF inputs, without running the editor or the Lean readers."""
from pathlib import Path
import gzip
import hashlib
import struct
import sys

HERE = Path(__file__).resolve().parent

def fixtures(out):
    data = bytearray(gzip.decompress((HERE/'seed.elf.gz').read_bytes()))
    assert hashlib.sha256(data).hexdigest() == '08d1beea84ebf63a49273db36e6ea58ce61439ecf715fc7e9b29b698f13b86cf'
    sht = struct.unpack_from('<Q', data, 40)[0]
    width,count = struct.unpack_from('<HH', data,58)
    sh = [struct.unpack_from('<IIQQQQIIQQ',data,sht+i*width) for i in range(count)]
    dyn, = [s for s in sh if s[1]==6]
    start = sh[dyn[6]][4]
    cell,current = next((i+8,struct.unpack_from('<Q',data,i+8)[0])
                        for i in range(dyn[4],dyn[4]+dyn[5],16)
                        if struct.unpack_from('<Q',data,i)[0]==15)
    assert (start,cell,current)==(912,64944,72)
    for code in [current+1,current+256]:
        data[start+code:start+code+2]=b'Z\0'
    (out/'valid').write_bytes(data)
    separate=bytearray(data)
    size=sh[dyn[6]][5]
    linked=bytes(data[start:start+size])
    assert linked.count(b'libc.so.6\0')==1
    struct.pack_into('<Q',separate,sht+dyn[6]*width+24,len(separate))
    separate.extend(linked.replace(b'libc.so.6\0',b'libq.so.6\0'))
    (out/'split').write_bytes(separate)
    struct.pack_into('<Q',data,sht+dyn[6]*width+32,cell+1-start)
    (out/'partial').write_bytes(data)

if __name__=='__main__':
    fixtures(Path(sys.argv[1]))
