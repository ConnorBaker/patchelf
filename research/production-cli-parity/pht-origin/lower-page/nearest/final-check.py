"""Compare public editors, two startup observations and every active section/LOAD coordinate."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path

def digest(b):
    return hashlib.sha256(b).hexdigest()

def geometry(b):
    ph,sh=struct.unpack_from('<QQ',b,32)
    pw,pc,sw,sc=struct.unpack_from('<HHHH',b,54)
    rows=[struct.unpack_from('<IIQQQQQQ',b,ph+i*pw) for i in range(pc)]
    secs=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*sw) for i in range(sc)]
    return ph,sh,rows,secs

def contiguous_space(data, page):
    ph,sh,rows,secs=geometry(data)
    # Fixed other program and section extents, file-zero LOAD can expand to
    # the end of its already mapped first page. Old table is released.
    claimed=[(0,64),(sh,sh+64*len(secs))]
    for row in rows:
        kind,flags,off,va,pa,fs,ms,al=row
        if kind not in (0,6) and not (kind==1 and off==0):
            claimed.append((off,off+fs))
    claimed += [(sh[4],sh[4]+sh[5]) for sh in secs if sh[1] not in (0,8)]
    used=set(x for lo,hi in claimed for x in range(lo,min(hi,page)))
    spaces=[]
    lo=0
    for i in range(page+1):
        if i==page or i in used:
            if lo<i: spaces.append((lo,i))
            lo=i+1
    return max(spaces,key=lambda pair:pair[1]-pair[0])

def inspect(path):
    b=path.read_bytes()
    off,_,rows,_=geometry(b)
    guest=subprocess.run([a.qemu,'-L',a.sysroot,path],capture_output=True,timeout=15)
    probe=subprocess.run([a.qemu,'-L',a.auxroot,path],capture_output=True,timeout=15,check=True).stdout
    addr,width,count=struct.unpack_from('<QQQ',probe)
    assert count==len(rows) and width==56
    stop=24+width*count
    assert len(probe) in (stop+8,stop+16)
    read,=struct.unpack_from('<q',probe,len(probe)-8)
    return dict(sha=digest(b),size=len(b),guest=guest.returncode,stdout=guest.stdout.decode(),
                supplied=addr,count=count,width=width,complete=probe[24:stop]==b[off:off+width*count],
                lowRead=read,lowBytes=probe[stop:-8].hex())

def execute(data,key):
    d=a.out/key;d.mkdir()
    src=d/'source';src.write_bytes(data);src.chmod(0o755)
    out={'source':inspect(src)}
    for label,ed in [('before',a.before),('after',a.after)]:
        dest=d/label
        subprocess.run([ed,'--set-rpath','/lib/'+'r'*200,'--output',dest,src],check=True)
        out[label]=inspect(dest)
    old=(d/'before').read_bytes(); new=(d/'after').read_bytes()
    if old!=new:
        offset,sh,rows,secs=geometry(old); no,ns,nr,ss=geometry(new)
        shift=len(new)-len(old)
        assert shift==4096 and new[shift:]==old and len(nr)==len(rows)+1
        assert nr[2][:6]==(1,4,0,nr[2][3],nr[2][3],64+56*len(nr))
        diffs=[]
        paired=nr[:2]+nr[3:]
        for i,(x,y) in enumerate(zip(rows,paired,strict=True)):
            changed=[j for j,(u,v) in enumerate(zip(x,y)) if u!=v]
            if changed: diffs.append([i,changed])
            if i>0:
                assert all(x[j]==y[j] for j in range(8) if j!=2)
                assert y[2] == (0 if x[2]==x[5]==x[6]==0 else x[2]+shift)
                if x[0]==1: assert old[x[2]:x[2]+x[5]]==new[y[2]:y[2]+y[5]]
        changed_sections=[]
        for i,(x,y) in enumerate(zip(secs,ss,strict=True)):
            assert all(x[j]==y[j] for j in range(10) if j!=4)
            if x[4]!=y[4]:
                assert y[4]==x[4]+shift
                changed_sections.append(i)
        out['changes']=dict(extraBytes=shift,ehdrBytes=[i for i in range(64) if old[i]!=new[i]],
                oldPhOff=offset,newPhOff=no,oldShOff=sh,newShOff=ns,modifiedPrograms=diffs,
                shiftedSectionOrdinals=changed_sections,oldFileAsSuffix=True,
                firstPageLargestFree=contiguous_space(old,4096))
    assert src.read_bytes()==data
    return out

p=argparse.ArgumentParser(description=__doc__)
for f in ['source','before','after','qemu','sysroot','auxroot','out']:
    p.add_argument('--'+f,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
base=a.source.read_bytes()
ph,_,rows,_=geometry(base)
last=max(i for i,r in enumerate(rows) if r[0]==1)
stack=next(i for i,r in enumerate(rows) if r[0]==0x6474e551)
results={}
for key,size,pointer,extent in [('budget1',0x3fdf29,None,0),('large_bss',12*1024*1024,None,0),
                                 ('lower_claim',0x3fdf29,0x1ff000,0),('adjacent_claim',0x3fdf29,0x1fefff,0),
                                 ('crossing_claim',0x3fdf29,0x1fe800,0x1000),
                                 ('full_claim',0x3fdf29,0x10000,0x1f0000)]:
    b=bytearray(base);struct.pack_into('<Q',b,ph+last*56+40,size)
    if pointer is not None:
        struct.pack_into('<Q',b,ph+stack*56+16,pointer)
        struct.pack_into('<Q',b,ph+stack*56+40,extent)
    results[key]=execute(bytes(b),key)
dy=next(r for r in rows if r[0]==2)
debug=next(i for i in range(dy[2],dy[2]+dy[5],16) if struct.unpack_from('<Q',base,i)[0]==21)
for name,stackAddress,debugAddress in [('stackLower',0x1fe000,0x1ff000),('debugLower',0x1ff000,0x1fe000)]:
    b=bytearray(base)
    struct.pack_into('<Q',b,ph+last*56+40,0x3fdf29)
    struct.pack_into('<Q',b,ph+stack*56+16,stackAddress)
    struct.pack_into('<Q',b,debug+8,debugAddress)
    results[name]=execute(bytes(b),name)
assert all(r['source']['guest']==0 and r['source']['stdout']=='42' for r in results.values())
assert all(r['before']['guest']==127 and not r['before']['complete'] for r in results.values())
for key in ['budget1','large_bss','adjacent_claim']:
    r=results[key];assert r['after']['guest']==0 and r['after']['stdout']=='42' and r['after']['complete']
    assert r['source']['lowRead']==-14 and r['after']['lowRead']==8
r=results['lower_claim']
assert r['after']['guest']==0 and r['after']['complete'] and r['after']['lowRead']==-14
assert r['after']['supplied']==0x1fe040
r=results['crossing_claim']; assert r['after']['guest']==0 and r['after']['complete']
assert r['after']['supplied']==0x1fd040 and r['after']['lowRead']==-14
r=results['full_claim']; assert r['before']==r['after']
for key in ['stackLower','debugLower']:
    r=results[key]
    assert r['after']['guest']==0 and r['after']['complete']
    assert r['after']['supplied']==0x1fd040 and r['after']['lowRead']==-14

(a.out/'result.json').write_text(json.dumps(results,indent=2)+'\n')
