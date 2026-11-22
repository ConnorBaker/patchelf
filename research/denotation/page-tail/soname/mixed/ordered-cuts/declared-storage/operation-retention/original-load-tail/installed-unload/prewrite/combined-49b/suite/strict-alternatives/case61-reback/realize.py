"""Realize conflicting old file and old virtual spellings by rebacking the selected LOAD."""
import struct
from pathlib import Path


def roles(test):
    text=Path(test).read_text()
    ns={'struct':struct}
    exec(text[text.index('class Elf:'):text.index("probe=r'''")],ns)
    return ns['Elf']


def image(source, test, opaque='none', keep=False, old_spelling=b'/old\0', requested=b'/x\0', quantum=None):
    Elf=roles(test)
    b=bytearray(source)
    e=Elf(b)
    qi,ph=next((i,h) for i,h in enumerate(e.ph) if h[0]==1 and h[1]==6)
    _,flags,pos,va,_,size,mem,align=ph
    assert size==mem and pos+size==len(b) and align==65536
    di,dp=e.which(2),e.ph[e.which(2)]
    si,sp=e.sh[b'.dynstr']
    old=sp[4]; pool=b[old:old+sp[5]]
    assert old_spelling.endswith(b'\0') and requested.endswith(b'\0') and len(requested)>1
    index=pool.index(old_spelling)
    n=len(old_spelling)
    mark=old+index
    if opaque!='none':
        k=e.which(0x6474e550)
        struct.pack_into('<II6Q',b,e.po+k*56,0x6fffffb0,4,mark,va+mark-pos,va+mark-pos,n,n,1)
    src=bytes(b)
    step=align if quantum is None else quantum
    assert step in [4096,8192,16384,32768,65536] and step<=align
    start=pos+((len(b)-pos+step-1)//step)*step
    new_pool_at=start+size
    new_pool_va=va+size
    assert new_pool_at >= len(b)
    b.extend(bytes(start-len(b)));b.extend(src[pos:pos+size])
    if len(requested) <= n:
        chosen=index;pool[index:index+n]=requested.ljust(n,b'\0')
    else:
        chosen=len(pool);pool[index:index+n]=bytes(n);pool.extend(requested)
    b.extend(pool)
    if not keep:b[mark:mark+n]=bytes(n)
    # Congruent file and virtual coordinates preserve all admitted page sizes.
    def word(at,x):struct.pack_into('<Q',b,at,x)
    for j,p in enumerate(e.ph):
        if j==qi or p[0] in (2,0x6474e552):
            word(e.po+56*j+8,start+(p[2]-pos))
    word(e.po+56*qi+48,step)
    for field in (32,40):word(e.po+56*qi+field,size+len(pool))
    for name,(j,s) in e.sh.items():
        if not s[2]&2 or not pos<=s[4]<pos+size:continue
        if j==si:
            word(e.so+64*j+16,new_pool_va); word(e.so+64*j+24,new_pool_at);word(e.so+64*j+32,len(pool))
        else:word(e.so+64*j+24,start+(s[4]-pos))
    # Retain the original dynamic row order and its exact first terminator.
    for off in range(dp[2],dp[2]+dp[5]-15,16):
        tag,val=struct.unpack_from('<QQ',src,off)
        if tag==0:break
        if tag==5:
            assert val==sp[3];word(start+(off-pos)+8,new_pool_va)
        if tag in (15,29):
            assert val==index;word(start+(off-pos)+8,chosen)
        if tag==10:word(start+(off-pos)+8,len(pool))
    if opaque=='moved':
        word(e.po+k*56+8,start+(mark-pos))
    return src,bytes(b)
