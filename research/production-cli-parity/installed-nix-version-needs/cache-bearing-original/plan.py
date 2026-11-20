"""Project a stationary fitting path edit and cache removal from an original ELF64 LE."""
from pathlib import Path
import struct,hashlib,json,sys
def digest(b): return hashlib.sha256(b).hexdigest()
def project(src,request,force):
    out=bytearray(src); patches=[]
    def put(pos,data,role):
        assert pos+len(data)<=len(src)
        if data!=src[pos:pos+len(data)]:
            for lo,hi,_ in patches:
                assert not (pos<hi and lo<pos+len(data)), (pos,role,lo)
            patches.append((pos,pos+len(data),role))
            out[pos:pos+len(data)]=data
    def u(fmt,off): return struct.unpack_from('<'+fmt,src,off)
    assert src[:6] == b'\x7fELF\x02\x01'
    ph,sh=u('QQ',32); pn=u('H',56)[0]; sn,ss=u('HH',60)
    rows=[u('IIQQQQIIQQ',sh+i*64) for i in range(sn)]
    names=src[rows[ss][4]:rows[ss][4]+rows[ss][5]]
    cache,=[i for i,r in enumerate(rows) if names[r[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache']
    note=rows[cache]; put(note[4],bytes(note[5]),'note')
    phs=[u('IIQQQQQQ',ph+i*56) for i in range(pn)]
    survivors=[(i,p) for i,p in enumerate(phs) if not (p[0] in (1,4) and (p[2],p[5])==(note[4],note[5]))]
    put(56,struct.pack('<H',len(survivors)),'phnum')
    put(60,struct.pack('<HH',sn-1,ss-(ss>cache)),'shnum+names')
    for new,(old,p) in enumerate(survivors):
        p=list(p)
        if p[0]==6: p[4:7]=[p[3],len(survivors)*56,len(survivors)*56]
        put(ph+new*56,struct.pack('<IIQQQQQQ',*p),'pht')
    def adj(i): return 0 if i==cache else i-(i>cache)
    refs=0
    for i,row in enumerate(rows):
        if i==cache: continue
        r=list(row); r[6]=adj(r[6])
        if r[1] in (4,9) or r[2]&64: r[7]=adj(r[7])
        put(sh+(i-(i>cache))*64,struct.pack('<IIQQQQIIQQ',*r),'sht')
        if r[1] in (2,11):
            assert r[5]%24==0
            for j in range(r[4],r[4]+r[5],24):
                owner=u('H',j+6)[0]
                if cache<=owner<min(sn,0xff00):
                    put(j+6,struct.pack('<H',adj(owner)),'st_shndx');refs+=1
                    if owner==cache and src[j+4]&15==3: put(j+8,bytes(8),'st_value')
    dyn,=[r for r in rows if r[1]==6]
    pool=rows[dyn[6]]
    rows_=list(range(dyn[4],dyn[4]+dyn[5],16))
    tagpos,=[p for p in rows_[:next(i for i,p in enumerate(rows_) if u('Q',p)[0]==0)] if u('Q',p)[0] in (15,29)]
    base=pool[4]+u('Q',tagpos+8)[0];stop=src.index(b'\0',base)
    assert len(request)<=stop-base
    put(base,request+b'\0'+b'X'*(stop-base-len(request)-1)+(b'\0' if len(request)<stop-base else b''),'path')
    put(tagpos,struct.pack('<Q',15 if force else 29),'path-mode')
    return bytes(out), dict(cache=cache,old_programs=pn,new_programs=len(survivors), symbols=refs,patches=patches)
if __name__=='__main__':
    import subprocess
    inputs=Path(sys.argv[1]); editor=Path(sys.argv[2]); dst=Path(sys.argv[3]); rec=[]
    for name in ('cli','lib'):
        src=inputs/(name+'-cached');raw=(Path(sys.argv[4])/name/'request').read_bytes()
        for force in (False,True):
            expected,case=project(src.read_bytes(),raw,force)
            target=dst/(name+str(force)+'.out')
            p=subprocess.run([editor,*(['--force-rpath'] if force else []),'--set-rpath',raw,'--output',target,src],capture_output=True)
            case.update(name=name,force=force,status=p.returncode,input=digest(src.read_bytes()),request=digest(raw),expected=digest(expected),output=digest(target.read_bytes()) if target.exists() else None)
            rec.append(case)
    print(json.dumps(rec))
