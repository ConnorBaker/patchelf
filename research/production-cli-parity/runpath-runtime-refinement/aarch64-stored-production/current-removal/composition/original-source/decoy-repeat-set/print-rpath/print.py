"""Compare the normal ELF path printer, upstream, readelf and distinguished native APT libraries."""
import argparse,hashlib,json,os,re,resource,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('out','apt','provider','cli','cpp','readelf','repeats','current_repeats'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();resource.setrlimit(resource.RLIMIT_CORE,(0,0))
sha=lambda b:hashlib.sha256(b).hexdigest()
orig=a.apt.read_bytes();prov=a.provider.read_bytes()
assert sha(orig)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert sha(prov)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
assert sha(a.cpp.read_bytes())=='2e9661649bcdbef36a4e8dd664848a87467a4fbf20d58f26a9d41fc9465960a9'
# Each spelling has its own callable provider. Keep bytes throughout execution and capture.
markers={b'A':b'9.7.6',b'B':b'8.6.4',b'\xff':b'7.5.3',b'\xef\xbf\xbd':b'6.4.2',b'GLIBCXX_3.4.32':b'5.3.1'}
for name,mark in markers.items():
    folder=os.fsencode(a.out)+b'/'+name;os.mkdir(folder)
    with open(folder+b'/libapt-private.so.0.0','wb') as f:f.write(prov.replace(b'2.8.4\0',mark+b'\0'))
rows={}; sh=struct.unpack_from('<Q',orig,40)[0];dy=sh+21*64;sy=sh+5*64;ph=64+4*56; table=64480;pool=2016;sz=1703
A=1664;B=1667;F=1670;U=1673
def put(b,o,fmt,*vs):struct.pack_into('<'+fmt,b,o,*vs)
def make(rr):
    b=bytearray(orig)
    for i,name in [(A,b'A'),(B,b'B'),(F,b'\xff'),(U,b'\xef\xbf\xbd')]:b[pool+i:pool+i+len(name)+1]=name+b'\0'
    for i,(t,x) in enumerate(rr):put(b,table+(31+i)*16,'QQ',t,x)
    assert len(rr)<6;put(b,table+(31+len(rr))*16,'QQ',0,0)
    return b
def run(cmd,**kw):
    r=subprocess.run(cmd,capture_output=True,timeout=20,**kw);return r.returncode,r.stdout,r.stderr
def sample(key,b):
    target=a.out/(key+'.elf');target.write_bytes(b);target.chmod(0o755)
    z={'sha':sha(b)}
    env={'PATH':os.defpath,'LC_ALL':'C'}
    for name,bin in [('current',a.cli),('upstream',a.cpp)]:
        rc,out,err=run([bin,'--print-rpath',target],env=env)
        z[name]=[rc,out.hex(),err.decode(errors='backslashreplace').strip()]
    rc,out,err=run([a.readelf,'-dW',target],env=env)
    z['readelf']=[rc,[l.hex() for l in out.splitlines() if b'(RUNPATH)' in l or b'(RPATH)' in l],err.decode(errors='backslashreplace').strip()]
    rc,out,err=run([target,'--version'],cwd=a.out,env={**env,'LD_DEBUG':'libs'})
    chosen=re.findall(br'calling init: (.*libapt-private.so.0.0)\s*$',err,re.M)
    z['native']=[rc,out.decode(errors='backslashreplace').strip(),[c.hex() for c in chosen]]
    assert target.read_bytes()==b;rows[key]=z
def pack(key,b):sample(key,b)
pack('apt',orig)
for key,rr in {'absent':[],'r-only':[(15,A)],'run-only':[(29,B)],'r-r':[(15,A),(15,B)],'run-run':[(29,A),(29,B)],
  'r-run':[(15,A),(29,B)],'run-r':[(29,B),(15,A)],'mixed':[(15,A),(29,A),(29,B),(15,A)],
  'empty-run':[(29,0)],'r-empty-run':[(15,A),(29,0)],'empty-run-r':[(29,0),(15,A)],
  'empty-r-run':[(15,0),(29,B)],'raw-ff':[(29,F)],'literal-replacement':[(29,U)],
  'bad-r-before-run':[(15,1703),(29,A)],'bad-r-after-run':[(29,A),(15,1703)],
  'bad-run-shadowed':[(29,1703),(29,A)],'bad-selected':[(29,1703)]}.items():pack(key,make(rr))
for key,tag in [('bad-needed',1),('bad-soname',14)]:
    b=make([(29,A),(tag,1703)]);pack(key,b)
b=make([(29,A)]);put(b,table+33*16,'QQ',29,B);pack('after-stop',b)
b=make([(29,A)]);put(b,dy+40,'I',1000);pack('invalid-link',b)
b=make([(29,A)]);put(b,dy+40,'I',13);pack('non-strtab-link',b)
for key,delta in [('renamed-strtab',6),('renamed-dynamic',21)]:
    b=make([(29,A)]);s=sh+delta*64;off=struct.unpack_from('<I',b,s)[0];name=65680+off
    assert b[name]==46;b[name+1]=ord('X');pack(key,b)
for isRuntime,isLinked,label in [(0,0,'matched-original'),(1,0,'runtime-only'),(0,1,'linked-only'),(1,1,'numeric-both')]:
    b=make([(29,A)]); copy=11000;b[copy:copy+sz]=b[pool:pool+sz];b[copy+A]=ord('B')
    # Back this second pool in the original RX LOAD; it is disjoint from existing sorted RW LOAD.
    rx=64+2*56
    put(b,rx+32,'QQ',copy+sz,copy+sz)
    sec=sh+26*64;put(b,sec+4,'I',3);put(b,sec+8,'QQQQ',2,copy,copy,sz)
    if isRuntime:put(b,table+13*16+8,'Q',copy)
    if isLinked:put(b,dy+40,'I',26)
    pack('pool-'+label,b)
for linked,runtime,label in [([],[(29,A)],'runtime-only'),([(29,A)],[],'section-only'),([(29,A)],[(29,B)],'opposite')]:
    b=make(runtime); s=make(linked);pos=14000;b[pos:pos+592]=s[table:table+592];put(b,dy+24,'Q',pos);pack('rows-'+label,b)
for typ,label in [(0,'no-ptdynamic'),(8,'sht-nobits'),(1,'sht-progbits')]:
    b=make([(29,A)])
    if typ:put(b,dy+4,'I',typ)
    else:put(b,ph,'I',0)
    pack(label,b)
for k in ['1540','1541']:
    for phase in ['original','first','second']:sample(k+'-'+phase,(a.repeats/k/phase).read_bytes())
for k in ['1540','1541']:
    for phase in ['first','second']:sample('current-'+k+'-'+phase,(a.current_repeats/k/phase).read_bytes())
(a.out/'results.json').write_text(json.dumps({'binaries':{k:sha(getattr(a,k).read_bytes()) for k in ('cli','cpp','readelf')},'markers':{k.hex():v.decode() for k,v in markers.items()},'cases':rows},indent=2)+'\n')
for key,v in rows.items():print(key,v['current'][:2],v['upstream'][:2],v['native'][:2])
