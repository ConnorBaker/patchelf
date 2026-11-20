import ctypes
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

tool=os.environ['PATCHELF_BIN']
cc=os.getenv('CC','cc')
if not hasattr(ctypes.CDLL(None),'dlinfo'): raise SystemExit(77)

class Elf:
    def __init__(self,b):
        assert b[:6]==b'\x7fELF\x02\x01'
        self.data=b
        self.po,self.so=struct.unpack_from('<QQ',b,32)
        ps,pn,ss,sn,ni=struct.unpack_from('<5H',b,54)
        assert (ps,ss)==(56,64)
        self.ph=[struct.unpack_from('<II6Q',b,self.po+i*ps) for i in range(pn)]
        sh=[struct.unpack_from('<IIQQQQIIQQ',b,self.so+i*ss) for i in range(sn)]
        ns=sh[ni]
        names=b[ns[4]:ns[4]+ns[5]]
        self.sh={bytes(names[s[0]:].split(b'\0',1)[0]):(i,s) for i,s in enumerate(sh)}

    def which(self,t):
        return next(i for i,p in enumerate(self.ph) if p[0]==t)

    def payload(self,t):
        p=self.ph[self.which(t)]
        return self.data[p[2]:p[2]+p[5]]

probe=r'''
import ctypes as c,json,sys
class Map(c.Structure):
    _fields_=[('base',c.c_void_p),('name',c.c_char_p),('dynamic',c.c_void_p)]
class Dyn(c.Structure):
    _fields_=[('tag',c.c_int64),('value',c.c_uint64)]
so=c.CDLL(sys.argv[1]); result=c.c_void_p()
libc=c.CDLL(None); libc.dlinfo.argtypes=[c.c_void_p,c.c_int,c.POINTER(c.c_void_p)]
assert libc.dlinfo(so._handle,2,c.byref(result))==0
m=Map.from_address(result.value); rows=[]
for i in range(256):
    row=Dyn.from_address(m.dynamic+i*c.sizeof(Dyn))
    if row.tag==0: break
    rows.append((row.tag,row.value))
else: raise AssertionError('missing dynamic terminator')
pool=next(v for t,v in rows if t==5)
if pool < m.base: pool+=m.base
print(json.dumps([so.answer(),[(t,c.string_at(pool+v).decode()) for t,v in rows if t in (1,14,15,29)]]))
'''

with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp); src=root/'input'; out=root/'output'
    subprocess.run([cc,'-x','c','-','-o',src],input=b'int main(void){return 0;}',check=True)
    b=bytearray(src.read_bytes())
    if b[:6]!=b'\x7fELF\x02\x01': raise SystemExit(77)
    e=Elf(b); interp=e.payload(3).split(b'\0',1)[0]; ds=e.sh[b'.dynstr'][1]
    ip=e.ph[e.which(3)]
    assert ip[2]<ds[4]
    length=ds[4]+ds[5]-ip[2]
    struct.pack_into('<QQ',b,e.po+56*e.which(3)+32,length,length)
    original_libs=subprocess.check_output([tool,'--print-needed',src]).splitlines()
    name=next(s for s in original_libs if b'libc.so' in s)
    marker=b.index(name+b'\0',ds[4],ds[4]+ds[5]); vaddr=ds[3]+marker-ds[4]
    opaque=0x6fffffb0
    struct.pack_into('<II6Q',b,e.po+56*e.which(0x6474e550),opaque,4,marker,vaddr,vaddr,len(name),len(name),1)
    src.write_bytes(b); src.chmod(0o755); subprocess.run([src],check=True)
    old=os.fsdecode(bytes(interp)); directory,filename=os.path.split(old); new=directory+'/./'+filename
    for verb in ('--set-interpreter','set-interpreter'):
        subprocess.run([tool,verb,new,'--output',out,src],check=True)
        assert Elf(out.read_bytes()).payload(3).split(b'\0',1)[0]==os.fsencode(new)
        assert Elf(out.read_bytes()).payload(opaque)==name
        out.chmod(0o755); subprocess.run([out],check=True)
    subprocess.run([tool,'--set-interpreter',new,'--add-needed',name,'--output',out,src],check=True)
    assert Elf(out.read_bytes()).payload(3).split(b'\0',1)[0]==os.fsencode(new)
    assert Elf(out.read_bytes()).payload(opaque)==name
    assert subprocess.check_output([tool,'--print-needed',out]).splitlines()==[name,*original_libs]
    subprocess.run([out],check=True); assert src.read_bytes()==b

    # The section's entries end at DT_NULL. Extend the PT_DYNAMIC file extent
    # across the relocated string pool while keeping the table and LOAD bound.
    subprocess.run([cc,'-shared','-fPIC','-nostdlib','-Wl,-rpath,/old','-x','c','-','-o',src],
                   input=b'int answer(void){return 47;}',check=True)
    b=bytearray(src.read_bytes()); e=Elf(b)
    dsi,ds=e.sh[b'.dynstr']; _,dy=e.sh[b'.dynamic']
    ld=max((i for i,p in enumerate(e.ph) if p[0]==1),key=lambda i:e.ph[i][3])
    p=e.ph[ld]; assert p[5]==p[6]
    off=(len(b)+7)//8*8; b.extend(b'\0'*(off-len(b))+b[ds[4]:ds[4]+ds[5]])
    addr=p[3]+off-p[2]; struct.pack_into('<QQ',b,e.so+64*dsi+16,addr,off)
    row=next(i for i in range(dy[4],dy[4]+dy[5],16) if struct.unpack_from('<Q',b,i)[0]==5)
    struct.pack_into('<Q',b,row+8,addr)
    for i in [ld,e.which(2)]:
        length=len(b)-e.ph[i][2]+(512 if i==ld else 0)
        struct.pack_into('<QQ',b,e.po+i*56+32,length,length)
    b.extend(b'\0'*512); src.write_bytes(b)
    def live(file):
        return json.loads(subprocess.check_output([sys.executable,'-c',probe,file]))
    assert live(src)==[47,[[29,'/old']]]
    # Only complete PT_DYNAMIC records through DT_NULL are active. Excess
    # partial records do not change glibc's path; a truncated stop is refused.
    dynph=e.which(2); dynpos=e.ph[dynph][2]
    stop=next(i+16 for i in range(0,dy[5],16) if struct.unpack_from('<Q',b,dynpos+i)[0]==0)
    for tail in (-1,0,1,15,16):
        changed=bytearray(b)
        struct.pack_into('<QQ',changed,e.po+56*dynph+32,stop+tail,stop+tail)
        src.write_bytes(changed); out.write_bytes(b'sentinel')
        result=subprocess.run([tool,'--set-rpath','/x','--output',out,src],capture_output=True)
        if tail<0:
            assert result.returncode!=0 and b'unterminated' in result.stderr and out.read_bytes()==b'sentinel'
        else:
            assert result.returncode==0 and live(out)==[47,[[29,'/x']]]
        assert src.read_bytes()==changed
    src.write_bytes(b)
    for args,expected in [
        (['--add-needed',name],[[1,name.decode()],[29,'/old']]),
        (['add-needed',name],[[29,'/old'],[1,name.decode()]]),
        (['--set-soname','name.so'],[[14,'name.so'],[29,'/old']]),
        (['--set-rpath','/x'],[[29,'/x']]),
        (['--set-rpath','/new-and-long'],[[29,'/new-and-long']]),
        (['--set-rpath','/new-and-long','--no-clobber-old-sections'],[[29,'/new-and-long']]),
        (['--remove-rpath'],[])]:
        subprocess.run([tool,*args,'--output',out,src],check=True)
        actual=live(out)
        assert actual==[47,expected], (args,actual,expected)
        if args[0]=='--set-rpath':
            raw=out.read_bytes(); active=Elf(raw).sh[b'.dynstr'][1]
            assert b'/old\0' not in raw[active[4]:active[4]+active[5]]
            assert b'/old\0' not in raw[off:off+ds[5]]
        if args[0]=='--remove-rpath':
            assert b'/old\0' in out.read_bytes()[off:off+ds[5]]
        assert src.read_bytes()==b
    # A distinct unknown program reader in the inactive DYNAMIC tail still
    # requires the exact obsolete-looking path bytes.
    mark=b.index(b'/old\0',off,off+ds[5]); va=addr+mark-off
    shared=bytearray(b); slot=e.po+56*e.which(0x6474e550)
    struct.pack_into('<II6Q',shared,slot,opaque,4,mark,va,va,5,5,1)
    src.write_bytes(shared)

    import hashlib,shutil
    where=Path(os.environ['CASE61_PATH']);sent=b'untouched comparison destination';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    data={}
    for label,content in [('opaque',shared),('baseline',b)]:
        f=where/(label+'.so');f.write_bytes(content);result={'original':live(f),'sha':sha(f),'programs':list(Elf(content).ph),'writers':{}}
        for writer,exe in [('6e','/tmp/patchelf-chooser-retained-data-evzw7vv1/frozen'),('successor',str(where.parent/'frozen')),('upstream',str(where.parent/'suite/reference'))]:
            target=where/(label+'-'+writer+'.so');target.write_bytes(sent);target.chmod(0o640)
            command=[exe,'--set-rpath','/x','--output',str(target),str(f)]
            r=subprocess.run(command,capture_output=True); item={'command':command,'rc':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'keepsSentinel':target.read_bytes()==sent,'mode':target.stat().st_mode&0o777,'publishedSHA':sha(target),'sourceSHAAfter':sha(f)}
            if r.returncode==0:
                q=subprocess.run([sys.executable,'-c',probe,target],capture_output=True);item['loaded']={'rc':q.returncode,'stdout':q.stdout.decode(),'stderr':q.stderr.decode()}
                if label=='opaque':item['opaqueBytes']=Elf(target.read_bytes()).payload(opaque).hex()
            result['writers'][writer]=item
        data[label]=result
    (where/'outcomes.json').write_text(json.dumps(data,indent=2))
