"""Only the indicated 64-bit p_offset changes. Section bytes and every LOAD remain equal."""
import hashlib, pathlib, struct, subprocess, sys
d=pathlib.Path(sys.argv[1]); src=(d/'orig').read_bytes()
assert src[4:6]==b'\x02\x01'
start=struct.unpack_from('<Q',src,32)[0]; ent,n=struct.unpack_from('<HH',src,54)
rows=[start+ent*i for i in range(n)]
bytype={struct.unpack_from('<I',src,p)[0]:p for p in rows}
off=lambda k:struct.unpack_from('<Q',src,bytype[k]+8)[0]
for label,selected in [('original',[]),('interp',[3]),('dynamic',[2]),('both',[2,3])]:
    bs=bytearray(src)
    for k in selected:
        struct.pack_into('<Q',bs,bytype[k]+8,off(5-k))
    (d/(label+'.elf')).write_bytes(bs)
    print(label,hashlib.sha256(bs).hexdigest())
zero=bytearray(src);zero[56:58]=bytes(2);(d/'without.elf').write_bytes(zero)
