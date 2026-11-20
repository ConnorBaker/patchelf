"""Record source-selected relocation reads against the actual zero-advance insertion supports."""
import argparse,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path

def digest(b):return hashlib.sha256(b).hexdigest()
def geometry(b):
    assert b[:6]==b'\x7fELF\x02\x01'
    phoff,shoff=struct.unpack_from('<QQ',b,32)
    ps,pn,ss,sn,st=struct.unpack_from('<5H',b,54)
    ph=[struct.unpack_from('<II6Q',b,phoff+i*ps) for i in range(pn)]
    sh=[struct.unpack_from('<II4QII2Q',b,shoff+i*ss) for i in range(sn)]
    strings=sh[st]
    names=[b[strings[4]+s[0]:].split(b'\0',1)[0] for s in sh]
    ds=names.index(b'.dynstr')
    pool=sh[ds]; point=shoff+ds*ss
    def backing(addr,n):
        overlaps=[(i,p) for i,p in enumerate(ph) if p[0]==1 and p[3]<addr+n and addr<p[3]+p[6]]
        (i,p),=overlaps
        assert p[3]<=addr and addr+n<=p[3]+min(p[5],p[6])
        off=p[2]+addr-p[3]; assert off+n<=len(b)
        return i,off
    di,dyn=next((i,p) for i,p in enumerate(ph) if p[0]==2)
    dlo,doff=backing(dyn[3],dyn[5])
    assert doff==dyn[2]
    rows={}
    for off in range(doff,doff+dyn[5],16):
        k,v=struct.unpack_from('<QQ',b,off)
        if k==0:stop=off;break
        rows.setdefault(k,[]).append((v,off))
    else:raise ValueError('unterminated DYNAMIC')
    def get(k):
        x,=rows[k];return x
    layout=[]
    for role,lenTag in [(7,8),(17,18),(23,2),(36,35)]:
        if role not in rows:continue
        (addr,at),(size,_)=get(role),get(lenTag)
        kind=get(20)[0] if role==23 else role; stride=8 if kind==36 else 24 if kind==7 else 16
        countTag=0x6ffffff9 if kind==7 else 0x6ffffffa
        count=get(countTag)[0] if role not in (23,36) and countTag in rows else None
        l,off=backing(addr,size) if size else (None,0)
        eTag=37 if kind==36 else 9 if kind==7 else 19
        entry=get(eTag)[0] if eTag in rows else None
        assert size%stride==0 and (entry is None or entry==stride) and (count is None or count<=size//stride)
        if kind==36: assert entry==8 and (size==0 or b[off]%2==0)
        layout.append(dict(role=role,kind=kind,entry=entry,relative=count,
            rows=size//stride,span=[off,size],va=addr,load=l,dynamic_pointer_field=at+8,records_sha256=digest(b[off:off+size])))
    load,poolOff=backing(get(5)[0],get(10)[0]);assert poolOff==pool[4]
    seg=ph[load];cut=seg[2]+seg[5]
    assert seg[5]==seg[6]
    pos=(cut+pool[8]-1)//pool[8]*pool[8]
    text=b'$ORIGIN/lib';plen=pool[5]+len(text)+1
    srcWrites=[(name,off,8) for name,off in zip(('sh_offset','sh_addr','sh_size','p_filesz','p_memsz','DT_STRTAB','DT_STRSZ','slot.tag','slot.value'),(point+24,point+16,point+32,
             phoff+load*ps+32,phoff+load*ps+40,get(5)[1]+8,get(10)[1]+8,stop,stop+8))]+[('pool copy',pos,plen)]
    overlap=[(r['role'],name) for r in layout for name,x,n in srcWrites if r['span'][0]<x+n and x<sum(r['span'])]
    return dict(size=len(b),format='ELF64LE',ptDyn=di,dynBacking=[dlo,doff,dyn[5]],tables=layout,absent_roles=[t for t in (7,17,23,36) if t not in rows],scalarCopy=srcWrites,
                overlaps=overlap,body_sha256=digest(b),phoff=phoff,cut=cut,owner=load,phtStride=ps)
def run(cmd,check=True,env=None):
    return subprocess.run(list(map(str,cmd)),check=check,capture_output=True,text=True,env=env)
p=argparse.ArgumentParser(description=__doc__)
for k in ('lean','production','out'):p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args();r=a.production.resolve();exe=r/'.lake/build/bin/patchelf';a.out.mkdir(exist_ok=False)
q=a.out.resolve();tool=Path(__file__).resolve().with_name('ReadRoles.lean')
env=os.environ|{'LEAN_PATH':str(r/'.lake/build/lib/lean')+':'+str(r/'.lake/packages/Cli/.lake/build/lib/lean')}
def check(s,t,ok=True):
    a1=run([a.lean.resolve(),'--run',tool,s,t],check=False,env=env)
    assert (a1.returncode==0)==ok,(a1.stderr,a1.stdout)
    return [a1.returncode,(a1.stdout+a1.stderr).strip()]
def target(s,t):
    run([exe,'--set-rpath','$ORIGIN/lib','--output',t,s])
    assert run([exe,'--print-rpath',t]).stdout=='$ORIGIN/lib\n'
    g=geometry(s.read_bytes());h=geometry(t.read_bytes())
    assert not g['overlaps'] and g['size']==h['size'] and g['tables']==h['tables']
    assert all(any(x<=i<x+n for _,x,n in g['scalarCopy']) for i,(a,b) in enumerate(zip(s.read_bytes(),t.read_bytes())) if a!=b)
    return dict(source=g,target={k:h[k] for k in ('size','ptDyn','dynBacking','tables','body_sha256')},actual=check(s,t))
rows={'production':digest(exe.read_bytes())}
for name in ('true','apt'):rows[name]=target(Path('/usr/bin')/name,q/name)
src=Path('/usr/bin/true')
g=rows['true']['source'];role=g['tables'][0]
data=bytearray(src.read_bytes());off,n=role['span'];new=(g['cut']+7)//8*8
assert data[new:new+n]==bytes(n) and role['load']==g['owner']
data[new:new+n]=data[off:off+n]
struct.pack_into('<Q',data,role['dynamic_pointer_field'],role['va']+new-off)
pht=g['phoff']+g['phtStride']*g['owner']; file=struct.unpack_from('<Q',data,pht+8)[0]
struct.pack_into('<QQ',data,pht+32,new+n-file,new+n-file)
alt=q/'moved';alt.write_bytes(data);alt.chmod(0o755);run([alt],env={'LD_BIND_NOW':'1'})
rows['different-backing']=dict(actual=check(src,alt),old=off,new=new,unchanged_section_bytes=digest(data[off:off+n]),native_exit=0,
    insertion=target(alt,q/'moved-edit'))
run([q/'moved-edit'],env={'LD_BIND_NOW':'1'})
data[new+16]^=1;bad=q/'different-addend';bad.write_bytes(data)
badg=geometry(data)
assert badg['tables'][0]['records_sha256']!=geometry(alt.read_bytes())['tables'][0]['records_sha256']
rows['same-pointer-changed-addend']=dict(actual=check(alt,bad,False),target=badg['body_sha256'],
    unchanged_section_bytes=digest(data[off:off+n]),pointer_unchanged=badg['tables'][0]['va']==geometry(alt.read_bytes())['tables'][0]['va'])
(q/'geometry.json').write_text(json.dumps(rows,indent=2)+'\n')
