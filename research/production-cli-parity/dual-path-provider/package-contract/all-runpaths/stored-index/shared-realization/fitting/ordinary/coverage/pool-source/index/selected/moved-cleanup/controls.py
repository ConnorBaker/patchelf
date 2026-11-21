"""Generate two controls by changing only the original SONAME value in its linked DYNAMIC."""
import hashlib
import struct

def digest(b):
    return hashlib.sha256(b).hexdigest()

def soname(source, suffix):
    assert digest(source) == 'e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
    shoff, = struct.unpack_from('<Q',source,40)
    stride,n = struct.unpack_from('<HH',source,58)
    sections = [struct.unpack_from('<IIQQQQIIQQ',source,shoff+i*stride) for i in range(n)]
    dyn, = [s for s in sections if s[1]==6]
    pool = sections[dyn[6]][4]
    rows = list(struct.iter_unpack('<QQ',source[dyn[4]:dyn[4]+dyn[5]]))
    path, = [i for tag,i in rows if tag==15]
    off = pool+path
    assert source[off-11:off+9]==b'GLIBC_2.17\0$ORIGIN/\0'
    index = path+3 if suffix else path-11
    row, = [k for k,(t,_) in enumerate(rows) if t==14]
    out = bytearray(source)
    struct.pack_into('<Q',out,dyn[4]+row*dyn[9]+8,index)
    return out
