"""Source-specific realizations. All offsets/rights are checked on the original 2b4 fixture."""
from hashlib import sha256
import struct

def place(src, tag=29, owner='rx'):
    f = bytearray(src)
    assert sha256(src).hexdigest()=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
    assert src[4:8] == bytes((1,1,1,0))
    def word(pos): return struct.unpack_from('<I',src,pos)[0]
    def put(pos,x): struct.pack_into('<I',f,pos,x)
    ph, sh = word(28),word(32)
    progs = [struct.unpack_from('<8I',src,ph+32*i) for i in range(8)]
    secs = [struct.unpack_from('<10I',src,sh+40*i) for i in range(38)]
    assert [(r[0],r[1],r[4],r[5],r[6]) for r in progs if r[0]==1] == [(1,0,1336,1336,5),(1,1336,288,292,6)]
    rx, rw = progs[2:4]
    cut = rw[1]+rw[4]
    pool, dynamic, bss = secs[7],secs[22],secs[26]
    assert (cut, pool[4],pool[5], dynamic[6], bss[1], bss[4], bss[5]) == (1624,548,74,7,8,cut,4)
    request=b'$ORIGIN/libs\0'
    payload=src[pool[4]:pool[4]+pool[5]]+request
    # For the RW variant, explicitly realize the original zero-filled BSS first.
    prefix = bytes(bss[5]) if owner=='rw' else b''
    if owner=='packed':
        # Transfer two whole nonallocated sections into the retired pool and
        # the precisely released four dormant rows. Keep a complete terminator.
        comment,aranges=secs[27:29]
        assert (comment[4],comment[5],aranges[4],aranges[5])==(cut,56,cut+56,32)
        assert comment[2]&2==0 and aranges[2]&2==0 and pool[5]>=comment[5]
        assert len(payload)<=comment[5]+aranges[5]
        tail=dynamic[4]+26*8
        assert src[tail:tail+32]==bytes(32) and tail+32==dynamic[4]+dynamic[5]
        f[pool[4]:pool[4]+56]=src[cut:cut+56]
        f[tail:tail+32]=src[aranges[4]:aranges[4]+32]
        put(sh+40*27+16,pool[4]);put(sh+40*28+16,tail)
        put(sh+40*22+20,26*8)
        put(ph+32*4+16,26*8);put(ph+32*4+20,26*8)
        f[cut:cut+len(payload)]=payload
        size=0
    else:
        size=(len(prefix)+len(payload)+3)//4*4
        f[cut:cut] = (prefix+payload).ljust(size,b'\0')
    pos=cut+len(prefix)
    selected, index = (rw,3) if owner=='rw' else (rx,2)
    va=selected[2]+pos-selected[1]
    length=pos+len(payload)-selected[1]
    put(ph+32*index+16,length);put(ph+32*index+20,length)
    assert rx[2]+(length if owner=='rx' else rx[5])<=rw[2]
    put(32,sh+size)
    for i,s in enumerate(secs):
        row=sh+size+40*i
        if i==7:
            put(row+12,va);put(row+16,pos);put(row+20,len(payload))
        elif size and s[4]>=cut and s[1]!=8:
            assert s[2]&2==0
            put(row+16,s[4]+size)
    dy,dl=dynamic[4:6]
    rows=[struct.unpack_from('<II',src,i) for i in range(dy,dy+dl,8)]
    stop=rows.index((0,0)); assert stop==24 and rows[stop+1]==(0,0)
    assert len(rows)==30
    for k,value in [(5,va),(10,len(payload))]:
        matches=[i for i,r in enumerate(rows[:stop]) if r[0]==k]
        assert len(matches)==1
        put(dy+8*matches[0]+4,value)
    put(dy+8*stop,tag);put(dy+8*stop+4,pool[5])
    # Rebase the actual static section symbol for the elected section.
    owners=[]
    for s in secs:
        if s[1] in (2,11):
            for p in range(s[4],s[4]+s[5],16):
                if int.from_bytes(src[p+14:p+16],'little')==7:
                    assert src[p+12]&15==3 and word(p+4)==pool[3]
                    owners.append(p)
                    put(p+(size if p>=cut else 0)+4,va)
    assert len(owners)==1
    f[7]=3
    return bytes(f)
