from pathlib import Path
import os,struct,sys,subprocess,json,hashlib,tempfile,ast
package,lake,mathlib,imports,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
d=Path(tempfile.mkdtemp(prefix='version alias ',dir=out))
def make(b,terminator=3707):
    # Match apt ELF64 sections by numeric type; use runtime file coordinates on this pinned fixture.
    sh=struct.unpack_from('<Q',b,40)[0]; stride,n=struct.unpack_from('<HH',b,58)
    sec=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*stride) for i in range(n)]
    ver,=[r for r in sec if r[1]==0x6ffffffe]; pool=sec[ver[6]]
    off=ver[4]
    while True:
        rev,cnt,file,aux,nxt=struct.unpack_from('<HHIII',b,off); a=off+aux
        for _ in range(cnt):
            h,flag,ndx,name,adv=struct.unpack_from('<IHHII',b,a)
            nm=b[pool[4]+name:].split(b'\0')[0]
            if ndx==7 and nm==b'GLIBC_2.34':
                pos=terminator-len(nm)
                assert pool[4]<=pos and 3707<pool[4]+pool[5] and b[pos:3719]==bytes(3719-pos)
                m=bytearray(b);m[pos:terminator]=nm
                struct.pack_into('<I',m,a+8,pos-pool[4]);return bytes(m),pos
            a+=adv
        if not nxt: break
        off+=nxt
    raise ValueError('missing required version')
src=Path('/usr/bin/apt').read_bytes(); assert hashlib.sha256(src).hexdigest()=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
b,pos=make(src)
source=d/'alias'
source.write_bytes(b)
env={k:os.environ[k] for k in ('HOME','LANG','LC_ALL','TMPDIR','PATH') if k in os.environ}
env['LEAN_PATH']=str(imports)
def run(args,**kwargs):
    return subprocess.run(args,cwd=mathlib,env=env,text=True,capture_output=True,timeout=120,**kwargs)
def lean(name,*args):
    return run([lake,'env','lean','--run',package/(name+'.lean'),*args],check=True).stdout.strip()
def native(path):
    path.chmod(0o755)
    r=run([path,'--version'])
    return [r.returncode,r.stdout.strip(),r.stderr.strip().replace(str(path),'OBJECT')]
digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
srcresult=native(source)
assert srcresult[:2]==[0,'apt 2.8.4 (arm64)']
report={'apt':hashlib.sha256(src).hexdigest(),'alias':digest(source),'native_source':srcresult,'copy_at':pos,'sources':{}}
for name,text in [('fresh','$ORIGIN/lib'),('stored','libc.so.6')]:
    target=d/name
    ready=lean('EagerReadyMain',name,source,text)
    edited=lean('EagerRunpathMain','eager',source,target,text)
    assert ready=='source Ready' and edited.endswith('.'+name)
    observations=lean('comparison/Inspect',source,target).splitlines()
    assert len(observations)==8
    old,new=map(lambda part:list(map(ast.literal_eval,part)),(observations[:4],observations[4:]))
    assert old[0][0]==[] and new[0][0]==[(29,list(text.encode()))]
    assert old[0][1:]==new[0][1:] and old[1:]==new[1:] and sum(map(len,old[3]))==54
    result=native(target)
    requirements=run(['readelf','-VW',target],check=True).stdout
    row=[line.strip() for line in requirements.splitlines() if 'Name:' in line and line.endswith('Version: 7')]
    assert len(row)==1
    if name=='fresh':
        assert result[0]==1 and 'GLIBC_2.34$ORIGIN/lib' in result[2] and 'GLIBC_2.34$ORIGIN/lib' in row[0]
    else:
        assert result==srcresult and 'Name: GLIBC_2.34 ' in row[0]
    assert source.read_bytes()==b
    report['sources'][name]=dict(target=digest(target),ready=ready,edited=edited,row=row[0],masked_counts=list(map(len,old[3])),native=result)
clear=d/'one-byte-clear'
data,_=make(src,3706)
clear.write_bytes(data)
assert native(clear)==srcresult
target=d/'clear-target'
assert lean('EagerReadyMain','fresh',clear,'$ORIGIN/lib')=='source Ready'
assert lean('EagerRunpathMain','eager',clear,target,'$ORIGIN/lib').endswith('.fresh')
assert native(target)==srcresult and clear.read_bytes()==data
report['one_byte_clear']={'source':digest(clear),'target':digest(target),'native':native(target),'terminator':3706}
print(json.dumps(report,indent=2))
