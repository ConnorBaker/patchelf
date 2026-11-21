from pathlib import Path
import struct
def cases(original):
    get = lambda at: struct.unpack_from('<I',original,at)[0]
    field = lambda b,at,val: struct.pack_into('<I',b,at,val)
    ph=get(28); interp=ph+32; p=get(interp+4); size=get(interp+16); va=get(interp+8)
    assert get(interp)==3 and (p,size)==(404,13)
    text=original[p:p+size];alt=p+4096
    assert not any(original[alt:alt+size+2]) and original[p+size:p+size+2]==bytes(2)
    seed=bytearray(original);seed[alt:alt+size]=text
    yield 'source',original
    yield 'seed',bytes(seed)
    alias=bytearray(seed);field(alias,interp+4,alt)
    assert sum(a!=b for a,b in zip(seed,alias))==1
    yield 'equal',bytes(alias)
    wrong=bytearray(alias);wrong[p+1]=ord('z');yield 'different',bytes(wrong)
    suffix=bytearray(alias);field(suffix,interp+16,size+2);field(suffix,interp+20,size+2)
    suffix[alt+size]=0x5a;yield 'suffix',bytes(suffix)
    invalid=bytearray(suffix);invalid[alt+size+1]=1;yield 'bad-final-nul',bytes(invalid)
    canonical=bytearray(original);field(canonical,interp+16,size+2);field(canonical,interp+20,size+2)
    canonical[p+size+1]=1;yield 'same-origin-invalid',bytes(canonical)
    null=ph+32*10
    assert get(null)==0
    for label,delta in [('overlap-zero',size-1),('overlap-live',1)]:
        w=bytearray(original)
        struct.pack_into('<8I',w,null,0x60000099,p+delta,va+delta,va+delta,1,1,4,1)
        yield label,bytes(w)
    # The second LOAD maps a later part of page 1. Its rounded prefix independently backs .interp.
    for label,ch in [('shadow-equal',None),('shadow-different',ord('z')),('shadow-suffix',None)]:
        b=bytearray(original); sh=get(32); sec=sh+40 # original .interp is section 1
        assert get(sec+16)==p
        ofs=p+4096; mirror=ofs+3*4096; width=size+(2 if label=='shadow-suffix' else 0)
        for row in [interp]:
            for k,val in [(4,ofs),(8,va+4096),(12,va+4096),(16,width),(20,width)]:field(b,row+k,val)
        for k,val in [(12,va+4096),(16,ofs),(20,width)]:field(b,sec+k,val)
        for sid in range(struct.unpack_from('<H',original,48)[0]):
            hdr=sh+40*sid
            if get(hdr+4) not in [2,11]:continue
            for sym in range(get(hdr+16),get(hdr+16)+get(hdr+20),16):
                if struct.unpack_from('<H',original,sym+14)[0]==1:
                    assert original[sym+12]&15==3 and get(sym+4)==va
                    field(b,sym+4,va+4096)
        first=ph+32*4
        assert get(first)==1
        for k,val in [(16,0x2400),(20,0x2400),(28,4096)]:field(b,first+k,val)
        # Keep ascending LOAD VAs: exchange the old spare and the existing last LOAD.
        b[null:null+32]=b[ph+32*5:ph+32*6]
        struct.pack_into('<8I',b,ph+32*5,1,0x4900,0x401900,0x401900,1,1,4,4096)
        b[ofs:ofs+size]=text;b[mirror:mirror+size]=text
        if ch:b[mirror+1]=ch
        if label=='shadow-suffix':b[mirror+size]=ord('S')
        yield label,bytes(b)
if __name__=='__main__':
    import sys
    d=Path(sys.argv[1])
    for label,b in cases((d/'source').read_bytes()): (d/label).write_bytes(b)
