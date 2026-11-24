from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from collections import defaultdict
from itertools import groupby
import ctypes as C

HERE = Path(__file__).resolve().parent
TESTS = HERE.parents[3] / 'editor/tests'
sys.dont_write_bytecode = True
sys.path.insert(0, str(TESTS))
from comparison import sections, library
from rename import fixture

def shash(name):
    h=0
    for c in name:
        n=(h<<4)+c; high=n&0xf0000000
        h=(n^(high>>24))&~high
    return h

def ghash(name):
    h=5381
    for c in name: h=(h*33+c)&0xffffffff
    return h

def construct(src,dst,old,new):
    b=bytearray(src.read_bytes()); shoff,width,ss=sections(b)
    hi,t=next((i,s) for i,s in enumerate(ss) if s[1]==0x6ffffff6)
    assert not any(s[1]==5 for s in ss)
    sym=ss[t[6]]; so=ss[sym[6]][4]
    pos=[so+struct.unpack_from('<I',b,k)[0] for k in range(sym[4],sym[4]+sym[5],sym[9])]
    names=[bytes(b[p:b.index(0,p)]) for p in pos]
    i=names.index(old)
    B,first,w,shift=struct.unpack_from('<4I',b,t[4])
    assert first<=i and old!=new and new not in names and len(old)==len(new)
    assert ghash(old)%B!=ghash(new)%B
    # All chains of this GNU fixture cover the whole suffix.
    starts=struct.unpack_from('<'+str(B)+'I',b,t[4]+16+8*w)
    assert sorted(s for s in starts if s)[0]==first
    covered=set()
    for k,head in enumerate(starts):
        if not head: continue
        j=head
        while True:
            assert j not in covered and ghash(names[j])%B==k
            covered.add(j)
            h=ghash(names[j]); bits=struct.unpack_from('<Q',b,t[4]+16+8*((h//64)%w))[0]
            assert (bits>>(h%64)) & (bits>>((h>>shift)%64)) & 1
            cell=struct.unpack_from('<I',b,t[4]+16+8*w+4*(B+j-first))[0]
            assert cell>>1==ghash(names[j])>>1
            if cell&1: break
            j+=1
    assert covered==set(range(first,len(names)))
    for p,n in zip(pos,names):
        if n==old: b[p:p+len(old)]=new
    now=[bytes(b[p:b.index(0,p)]) for p in pos]
    assert now==[new if n==old else n for n in names]
    K=min(B,(t[5]-8)//4-len(names))
    assert K>0
    heads=[0]*K; links=[0]*len(names)
    for j in reversed(range(first,len(names))):
        k=shash(now[j])%K; links[j],heads[k]=heads[k],j
    expected=defaultdict(list); observed=defaultdict(list)
    for j in range(first,len(names)): expected[now[j]].append(j)
    for key,head in enumerate(heads):
        while head:
            assert shash(now[head])%K==key
            observed[now[head]].append(head)
            head=links[head]
    assert expected==observed
    # Reproduce the ordinal-preserving GNU shape selection on the same names.
    candidates=B
    while candidates:
        groups=[key for key,_ in groupby(ghash(n)%candidates for n in now[first:])]
        if len(groups)==len(set(groups)): break
        candidates//=2
    assert candidates==1
    wire=struct.pack(f'<2I{K}I{len(names)}I',K,len(names),*heads,*links)
    assert len(wire)<=t[5]
    b[t[4]:t[4]+len(wire)]=wire
    shstr=ss[struct.unpack_from('<H',b,62)[0]][4]
    assert b[shstr+t[0]:].startswith(b'.gnu.hash\0')
    hdr=shoff+hi*width
    struct.pack_into('<II',b,hdr,t[0]+4,5)
    struct.pack_into('<Q',b,hdr+32,len(wire)); struct.pack_into('<Q',b,hdr+56,4)
    d,=[s for s in ss if s[1]==6]
    tags=[p for p in range(d[4],d[4]+d[5],16) if struct.unpack_from('<Q',b,p)[0]==0x6ffffef5]
    assert len(tags)==1 and struct.unpack_from('<Q',b,tags[0]+8)[0]==t[3]
    struct.pack_into('<Q',b,tags[0],4)
    dst.write_bytes(b)
    j=heads[shash(new)%K];work=1
    while j!=i: assert j; j=links[j]; work+=1
    print(src.name,'table',t[5],len(wire),'buckets',B,K,'ordinal',i,'visits',1+i-starts[ghash(old)%B],1+i-first,work,flush=True)
    return i

def reverse(image,name):
    l=C.CDLL(str(image))
    dl=C.CDLL(None)
    dl.dlsym.argtypes=[C.c_void_p,C.c_char_p]; dl.dlsym.restype=C.c_void_p
    class Info(C.Structure):
        _fields_=[('fname',C.c_char_p),('base',C.c_void_p),('sname',C.c_char_p),('sym',C.c_void_p)]
    p=dl.dlsym(l._handle,name); assert p
    out=Info()
    dl.dladdr.argtypes=[C.c_void_p,C.POINTER(Info)]
    assert dl.dladdr(p,C.byref(out))
    print(out.sname or b'<no symbol>')

def compare(work):
    probe=work/'lookup'
    subprocess.run(['cc','-Wall','-Werror',TESTS/'rename_lookup.c','-ldl','-o',probe],check=True)
    orig=work/'libversioned.so'; fixture(orig,'gnu',library)
    new=work/'libversioned-sysv.so'
    i=construct(orig,new,b'vapi',b'zzzz')
    for p,n,missing in [(orig,'vapi','zzzz'),(new,'zzzz','vapi')]:
        answers=subprocess.check_output([probe,p,n,str(i),missing],text=True).split()
        assert answers==['22','11','22','22',n]
        print(*answers)
    lib=Path(subprocess.check_output(['c++','-print-file-name=libstdc++.so'],text=True).strip()).resolve()
    new=work/'stdcpp-sysv.so'; old=b'_ZNSt11range_errorD1Ev'; n=b'_ZNSt11range_errorQ1Ev'
    i=construct(lib,new,old,n)
    unique='_ZNSt10moneypunctIcLb0EE4intlE'
    for p,name in [(lib,old),(new,n)]:
        assert subprocess.check_output([probe,p,name,str(i)]).strip()==name+b' 1'
        found=subprocess.check_output([sys.executable,__file__,p,unique],text=True).strip()
        assert found==repr(unique.encode() if p==lib else b'<no symbol>')
        print('dladdr',found)
        # Hold bytes, address, chains and symbol ordinal fixed and vary the single binding.
        normal=bytearray(p.read_bytes()); _,_,ss=sections(normal)
        tab=next(row for row in ss if row[1]==11); pool=ss[tab[6]][4]
        at,=[i+4 for i in range(tab[4],tab[4]+tab[5],tab[9])
             if normal.startswith(unique.encode()+b'\0',pool+struct.unpack_from('<I',normal,i)[0])]
        assert normal[at]>>4==10
        normal[at]=16+(normal[at]&15)  # STB_GLOBAL
        control=work/'binding.so'; control.write_bytes(normal)
        positive=subprocess.check_output([sys.executable,__file__,control,unique],text=True).strip()
        assert positive==repr(unique.encode())
        print('dladdr/global',positive)

if __name__=='__main__':
    if len(sys.argv)>1:
        reverse(Path(sys.argv[1]),sys.argv[2].encode())
    else:
        with tempfile.TemporaryDirectory() as stage: compare(Path(stage))
