"""Two supplied realizations for the registered local GNU-ld ELF64 fixture."""
import struct


def headers(b):
    ph, sh = struct.unpack_from("<QQ", b, 32)
    _, ps, pn, ss, sn = struct.unpack_from("<5H", b, 52)
    assert ps == 56 and ss == 64
    return ([(ph+i*ps,struct.unpack_from("<II6Q",b,ph+i*ps)) for i in range(pn)],
            [(sh+i*ss,struct.unpack_from("<IIQQQQIIQQ",b,sh+i*ss)) for i in range(sn)])


def word(b,i,v):
    struct.pack_into("<Q",b,i,v)


def entry_load(src):
    # AArch64 ADRP x1, imm; LDRB w0,[x1,#imm12]; MOV x8,#93; SVC #0.
    entry, = struct.unpack_from("<Q",src,24)
    ph, _ = headers(src)
    load, = [r for _,r in ph if r[0]==1 and r[1]&1 and r[3]<=entry and entry+16<=r[3]+r[5]]
    at = load[2]+entry-load[3]
    adrp, ldrb, nr, svc = struct.unpack_from("<4I",src,at)
    assert adrp&0x9f00001f==0x90000001 and ldrb&0xffc003ff==0x39400020
    assert (nr,svc)==(0xd2800ba8,0xd4000001)
    pages=((adrp>>29)&3)|(((adrp>>5)&0x7ffff)<<2)
    if pages&(1<<20):pages-=1<<21
    return entry,at,(entry&~4095)+pages*4096+((ldrb>>10)&0xfff)


def tail(src, placed):
    # Single original RX LOAD followed by disjoint appended LOAD. Linux keeps
    # the nonwritable file page tail here; glibc supplies zero for this BSS.
    _,_,va=entry_load(src)
    assert entry_load(placed)==entry_load(src)
    ps=[r for _,r in headers(src)[0] if r[0]==1]
    qs=[r for _,r in headers(placed)[0] if r[0]==1]
    assert len(ps)==1 and qs[0]==ps[0] and len(qs)==2 and qs[1][3]//4096>va//4096
    p=ps[0]
    assert p[1]==5 and p[3]+p[5]<=va<p[3]+p[6] and va//4096==(p[3]+p[5]-1)//4096
    i=p[2]+va-p[3]
    assert all(t[1] in (0,8) or not (t[4]<=i<t[4]+t[5]) for _,t in headers(placed)[1])
    b=bytearray(placed); b[i]=src[i]; return bytes(b)


def add_layout(src, added_output, placed, request):
    # Reuse the placed RUNPATH program table and the ordinary ADD's actual
    # active tags. The old RPATH must still be selected after NEEDED/SONAME.
    b=bytearray(placed)
    ph,sec=headers(b); _,old=headers(src); _,added=headers(added_output)
    dyn_i,= [i for i,(_,s) in enumerate(sec) if s[1]==6]
    sd,ds=sec[dyn_i];pd,dp=next((i,p) for i,p in ph if p[0]==2)
    sp,pool=sec[ds[6]]; _,prior=old[ds[6]]
    oldpool=src[prior[4]:prior[4]+prior[5]]
    ad=added[dyn_i][1]; rows=list(struct.iter_unpack("<QQ",added_output[ad[4]:ad[4]+ad[5]]))
    original_rows=list(struct.iter_unpack("<QQ",src[old[dyn_i][1][4]:old[dyn_i][1][4]+old[dyn_i][1][5]]))
    oldrow=dict(original_rows); assert [k for k,v in rows]==[1,14,16,15,4,0x6ffffef5,5,6,10,11,0]
    oldpath=oldpool[oldrow[15]:].split(b"\0",1)[0]
    assert oldrow[10]==len(oldpool) and oldpool[-1]==0
    newpool=oldpool+oldpath+b"\0"+request+b"\0"
    lp,load=next((i,p) for i,p in ph if p[0]==1 and p[2]<=pool[4]<p[2]+p[5])
    poolpos=len(b);poolva=load[3]+poolpos-load[2]
    word(b,sp+16,poolva);word(b,sp+24,poolpos);word(b,sp+32,len(newpool))
    b.extend(newpool)
    for i in [32,40]:word(b,lp+i,len(b)-load[2])
    d=dict(rows);d.update({1:len(oldpool)+len(oldpath)+1,15:len(oldpool),5:poolva,10:len(newpool)})
    order=[1,14,16,4,0x6ffffef5,5,6,10,15,11,0]
    body=b"".join(struct.pack("<QQ",k,d[k]) for k in order)
    addr=old[dyn_i][1][3]-16; off=old[dyn_i][1][4]-16
    gotplt,g=sec[dyn_i-1];got=sec[dyn_i-2][1]
    assert g[4]+g[5]==ds[4] and not any(b[g[4]:g[4]+g[5]])
    saved=old[dyn_i][1]
    stop=off+saved[5]
    assert stop>=0x270 and saved[5]%16==0 and stop<=saved[4]+saved[5]
    vacant=prior[4]
    assert prior[5]>=g[5] and vacant%g[8]==0
    for _,r in sec:
        if r[1] not in (0,8):
            assert r[4]+r[5]<=vacant or vacant+g[5]<=r[4]
    b[vacant:vacant+g[5]]=bytes(g[5])
    word(b,gotplt+16,prior[3]);word(b,gotplt+24,vacant)
    assert struct.unpack_from("<Q",b,got[4])[0]==saved[3]
    word(b,got[4],addr)
    for i,v in [(sd+16,addr),(sd+24,off),(sd+32,stop-off),(pd+8,off),(pd+16,addr),(pd+24,addr),(pd+32,len(body)),(pd+40,len(body))]:
        word(b,i,v)
    b[off:off+len(body)]=body
    assert src[0x210:0x270]==b[0x210:0x270]
    return bytes(b)
