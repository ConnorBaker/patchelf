"""Elect the byte after BOTH original relocation arrays for an absent spelling."""
from pathlib import Path
import runpy, struct
from replay import info,bytes_at

grow=runpy.run_path(str(Path(__file__).resolve().parents[1]/'interior/interior.py'))['grow']

def beyond(src, path):
    sections=info(src);index,s=sections['.dynstr'];_,old_plt=sections['.rela.plt']
    start=old_plt[4]+old_plt[5];z=start+len(path)+1
    assert b'\0' not in path
    if any(n[1]!=8 and n[5] and max(n[4],start)<min(n[4]+n[5],z) for _,n in sections.values()):
        raise ValueError('occupied after original PLT array')
    assert not any(src[start:z])
    # The earlier construction already relocates the two active arrays and section symbols.
    out=bytearray(grow(src,''))
    out[old_plt[4]:start]=bytes_at(src,old_plt)
    out[start:z]=path+b'\0'
    sh=struct.unpack_from('<Q',src,40)[0];stride=struct.unpack_from('<H',src,58)[0]
    struct.pack_into('<Q',out,sh+index*stride+32,z-s[4])
    _,dyn=sections['.dynamic']
    for i in range(dyn[4],dyn[4]+dyn[5],16):
        tag=struct.unpack_from('<Q',out,i)[0]
        if tag==0:break
        if tag in (10,29):struct.pack_into('<Q',out,i+8,(z if tag==10 else start)-s[4])
    fresh=info(out)
    for n in ('.rela.dyn','.rela.plt'):
        _,a=sections[n];_,b=fresh[n]
        assert bytes_at(src,a)==bytes_at(out,a)==bytes_at(out,b)
    return bytes(out)
