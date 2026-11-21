from pathlib import Path
import sys,subprocess as sp,hashlib,json,struct
old,new,fixtures,special,reordered,original,dest=map(Path,sys.argv[1:]);dest.mkdir(); counted=dest/'request'
counted.write_bytes(b'/nonexistent\0Q')
def refs(b):
    u=lambda i:struct.unpack_from('<I',b,i)[0]
    h=lambda i:struct.unpack_from('<H',b,i)[0]
    s=u(32);sh=next(s+j*h(46) for j in range(h(48)) if u(s+j*h(46)+4)==6)
    ph=next(u(28)+j*h(42) for j in range(h(44)) if u(u(28)+j*h(42))==2)
    def names(p,n,pool):
        values=[]
        for q in range(p,p+n,8):
            k,v=struct.unpack_from('<II',b,q)
            if k==0:break
            if k in (1,14,15,29):values.append([k,v,b[pool+v:].split(b'\0',1)[0].hex()])
        return values
    p,n=u(ph+4),u(ph+16)
    addr=next(u(i+4) for i in range(p,p+n,8) if u(i)==5)
    owner=next(q for q in range(u(28),u(28)+h(42)*h(44),h(42)) if u(q)==1 and u(q+8)<=addr<u(q+8)+u(q+16))
    return [names(u(sh+16),u(sh+20),u(s+u(sh+24)*h(46)+16)),names(p,n,u(owner+4)+addr-u(owner+8))]
cases=[
 ('fit',original,['--force-rpath'],'/x'),
 ('mode',fixtures/'free.elf',[],'/nonexistent'),
 ('repeat',fixtures/'free.elf',['--force-rpath'],'/nonexistent'),
 ('growth',fixtures/'occupied.elf',['--force-rpath'],'/relocated/provider/lib-dir'),
 ('counted',fixtures/'free.elf',[],'@'+str(counted)),
 ('ordered',special/'split-order',[],'/nonexistent'),
 ('unequal',special/'split-different',['--force-rpath'],'nonexistent'),
 ('interleaved',reordered,[],'/nonexistent'),
 ('grouped',fixtures/'free.elf',['--set-interpreter','/packages/relocated/toolchain/lib/ld.so.1','--force-rpath'],'$ORIGIN/lib'),
 ('provider',fixtures/'provider.elf.prepared',[],'/nonexistent')]
summ={}
for n,src,flags,text in cases:
    rows=[]
    for label,cmd in [('before',old),('after',new)]:
        o=dest/(n+'-'+label);o.write_bytes(b'SENTINEL')
        p=sp.run([cmd,*flags,'--set-rpath',text,'--output',o,src],capture_output=True)
        b=o.read_bytes();row={'status':p.returncode,'stdout':p.stdout.hex(),'stderr':p.stderr.decode(),'sha':hashlib.sha256(b).hexdigest(),'size':len(b),'sentinel':b==b'SENTINEL'}
        if not p.returncode:
            row['sourceRoles']=refs(src.read_bytes());row['outputRoles']=refs(b)
            if n=='counted':row['countedThroughNul']=counted.read_bytes()+bytes(1) in b
        else: assert b==b'SENTINEL'
        rows.append(row)
    assert rows[0]==rows[1],n
    summ[n]=rows[0]
print(json.dumps(summ,indent=2))
