"""Fixed ELF64LE AArch64 comparison: keep the original string pool, relocate the adjoining RELA table when needed."""
import os,struct,subprocess,sys,runpy
from pathlib import Path
def grow(src,raw):
    b=bytearray(src)
    rd=lambda fmt,i:struct.unpack_from('<'+fmt,b,i)
    def put(i,*ns): struct.pack_into('<'+'Q'*len(ns),b,i,*ns)
    ph,sh=rd('QQ',32)
    pe,pn,se,sn,ni=rd('5H',54)
    programs=[(ph+i*pe,rd('II6Q',ph+i*pe)) for i in range(pn)]
    sections=[(sh+i*se,rd('II4QII2Q',sh+i*se)) for i in range(sn)]
    names=sections[ni][1][4]
    named={bytes(b[names+s[0]:b.index(0,names+s[0])]):(i,s) for i,s in sections}
    sp,s=named[b'.dynstr']; rp,r=named[b'.rela.dyn']; _,dyn=named[b'.dynamic']
    assert s[1]==3 and r[1]==4 and s[3]==s[4] and s[8]==1 and r[3]==r[4] and r[8]==8
    q,x=next((off,p) for off,p in programs if p[0]==1)
    assert x[2]==x[3]==0 and x[5]==x[6]
    start=s[4]+s[5]; end=start+len(raw)+1
    active={tag:off for off in range(dyn[4],dyn[4]+dyn[5],16) for tag,val in [rd('QQ',off)] if tag}
    path=active.get(15,active.get(29)); tag,idx=rd('QQ',path)
    pos=s[4]+idx; endold=b.index(0,pos)
    ds=named[b'.dynsym'][1]; subs=[rd('I',i)[0] for i in range(ds[4],ds[4]+ds[5],ds[9])]
    if not any(b.index(0,s[4]+i)==endold for i in subs): b[pos:endold]=b'X'*(endold-pos)
    occupied=[(i,sec) for i,sec in sections if sec[1]!=8 and sec[5] and start<sec[4]+sec[5] and sec[4]<end]
    if occupied:
        assert occupied==[(rp,r)] and r[4]>=start and end<=r[4]+r[5]
        dst=(x[5]+7)//8*8; stop=dst+r[5]
        assert not any(sec[1]!=8 and sec[5] and dst<sec[4]+sec[5] and sec[4]<stop for _,sec in sections)
        assert not any(b[dst:stop]) and (stop+4095)//4096==(x[5]+4095)//4096
        assert rd('Q',active[7]+8)[0]==r[3] and rd('Q',active[8]+8)[0]==r[5]
        b[dst:stop]=b[r[4]:r[4]+r[5]]
        put(rp+16,dst,dst);put(active[7]+8,dst);put(q+32,stop,stop)
    if not occupied:
        # Repeated edit is our prior output; the remaining bytes belong to the vacated old RELA.
        assert s[4]+s[5]<r[4] and len(raw)>endold-pos
    b[start:end]=raw+b'\0';put(sp+32,end-s[4]);put(active[10]+8,end-s[4]);put(path,29,start-s[4])
    return bytes(b)
if __name__=='__main__':
    w=Path(os.environ['TMP_REVIEW']);root=Path(os.environ['PROJECT_ROOT'])
    m=runpy.run_path(str(root/'research/compact-editor/shared-path-inventory/replay.py'))
    for name,reader in [('official',None),('declared','object'),('direct','direct')]:
        orig=(w/(name+'.so')).read_bytes()
        for label,src,value in [('long',orig,m['LONG']),('short',orig,'shrt_rpth'),('again',None,m['LONG']+'__even_larger')]:
            file=w/(name+'-stable-'+label)
            if src is None: src=(w/(name+'-stable-long')).read_bytes()
            data=grow(src,value.encode());file.write_bytes(data)
            print(name,label,'fresh',m['cmd'](w/'editor/.lake/build/bin/patchelf','--print-rpath',file).strip(),end=' ')
            lines=m['cmd']('strings',file).splitlines();print('counts',sum(m['NAME'] in l for l in lines),sum(b'XXXXXXXX' in l for l in lines),end=' ')
            if reader: print(m['cmd'](sys.executable,'-c',m['READ'],file,reader,'14').strip())
            else: print('export',m['NAME'] in m['cmd']('nm','-D',file))
