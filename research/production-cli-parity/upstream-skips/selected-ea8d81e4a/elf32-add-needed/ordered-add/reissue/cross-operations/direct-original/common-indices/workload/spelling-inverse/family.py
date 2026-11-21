from pathlib import Path
from struct import pack_into

from grow import grow

def distinct(b):
    count=96
    new = grow(b,count)
    pool,linked=[b[i:i+136] for i in (0xec8,0x2000)]
    visible=lambda p,i:p[i:].split(b'\0',1)[0]
    offsets={}
    for i in range(len(pool)):
        name=visible(pool,i)
        if name==visible(linked,i) and name not in [b'',b'libbar.so',b'libfoo.so',b'libc.so.6']:
            offsets.setdefault(name,i)
    assert len(offsets)>=count
    for j,i in enumerate(list(offsets.values())[:count]):
        pack_into('<II',new,0x1f40+8*(j-count),1,i)
    return new

if __name__=='__main__':
    b=Path('witnessed.split').read_bytes()
    for s,name in [('witnessed.split','distinct'),('witnessed.split.suffix-joint','want.distinct')]:
        Path(name).write_bytes(distinct(Path(s).read_bytes()))
    n=bytearray(b)
    assert n[0x2000+116:0x2000+126]==b'libfoo.so\0' and n[0x2000+74:0x2000+84]==b'libc.so.6\0'
    n[0x2000+116:0x2000+126],n[0x2000+74:0x2000+84]=b'libc.so.6\0',b'libfoo.so\0'
    Path('no-common').write_bytes(n)
    # Make each enrolled role's requested spelling list pairwise distinct, including
    # the four old name slots, and request a proper suffix instead of an existing name.
    from struct import unpack_from
    unique=bytearray(b)
    pack_into('<I',unique,0x1f40+8+4,2)
    unique=grow(unique,96)
    pools=[b[i:i+136] for i in (0xec8,0x2000)]
    excludes={b'',b'libc.so.6',b'libfoo.so',b'libbar.so',b'bar.so',b'IO_stdin_used'}
    names={}
    for i in range(136):
        left,right=(p[i:].split(b'\0',1)[0] for p in pools)
        if left==right and left not in excludes:
            names.setdefault(left,i)
    assert len(names)>=96
    for j,i in enumerate(list(names.values())[:96]):
        pack_into('<II',unique,0x1f40+8*(j-96),1,i)
    Path('unique').write_bytes(unique)
    output=bytearray(unique)
    for start in [0x15b0,0x1f40-96*8]:
        pos=start
        while True:
            tag,index=unpack_from('<II',output,pos)
            if tag==0: break
            if tag==1 and index==126: pack_into('<I',output,pos+4,129)
            pos+=8
    Path('want.unique').write_bytes(output)
