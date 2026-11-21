"""Recreate altered inputs from the SHA-bound ordinary package executable."""
from pathlib import Path
from struct import pack_into, unpack_from
from hashlib import sha256

def create(root, original):
    assert sha256(original).hexdigest()=="654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    root=Path(root);root.mkdir(exist_ok=True)
    seed=original.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
    ph,sh=unpack_from("<II",seed,28)
    stride=unpack_from("<H",seed,46)[0]
    header=sh+13*stride
    pos,size=unpack_from("<II",seed,header+16)
    assert (pos,size)==(0x5000,575)
    sym,ent=0x4004,16
    single=bytearray(seed)
    for ordinal,ix in [(4,42),(5,8)]:pack_into("<I",single,sym+ordinal*ent,ix)
    (root/"single").write_bytes(single)
    duplicate=bytearray(single);duplicate[pos+31:pos+37]=b"VER_2\0"
    (root/"duplicate").write_bytes(duplicate)
    held=bytearray(single);pack_into("<I",held,sym+6*ent,31)
    for n in [63,64,256,257,320,512,575,1024,2048,4096,4097,64000]:
        s=bytearray(seed);pack_into("<I",s,0x6f88,n);(root/str(n)).write_bytes(s)
        if 256<=n<=4096:
            pack_into("<I",s,header+20,max(size,n));(root/f"extended-{n}").write_bytes(s)
            if n<=1024:
                t=bytearray(held);pack_into("<I",t,0x6f88,n);pack_into("<I",t,header+20,max(size,n))
                pack_into("<I",t,sym+3*ent,72);t[pos+72:pos+n]=b"K"*(n-73)+b"\0"
                (root/f"locked-{n}").write_bytes(t)
    rw=ph+8*32
    kind,file,va=unpack_from("<III",seed,rw);assert(kind,file,va)==(1,0x6ff4,0xaff4)
    dest=0x8000
    rows={unpack_from("<I",seed,q)[0]:q for q in range(0x6f54,0x6fe4,8)}
    assert unpack_from("<II",seed,rows[5])==(5,0x8000)
    for n in [8192,65536,262144]:
        for immutable in [False,True]:
            if immutable and n==262144:continue
            s=bytearray(held if immutable else seed)
            pool=s[pos:pos+size]+bytearray(n-size)
            if immutable:
                pack_into("<I",s,sym+3*ent,72);pool[72:]=b"K"*(n-73)+b"\0"
            s+=bytearray(dest-len(s));s+=pool
            pack_into("<II",s,header+16,dest,n)
            pack_into("<I",s,rows[10]+4,n)
            pack_into("<II",s,rw+16,dest+n-file,dest+n-file)
            pack_into("<I",s,rows[5]+4,va+dest-file)
            (root/(("fullheld-" if immutable else "full-")+str(n))).write_bytes(s)
            pack_into("<II",s,rw+16,16,16)
            pack_into("<8I",s,ph+9*32,1,dest,0x10000,0x10000,n,n,4,4096)
            pack_into("<I",s,rows[5]+4,0x10000)
            (root/(("ro-held-" if immutable else "ro-")+str(n))).write_bytes(s)
