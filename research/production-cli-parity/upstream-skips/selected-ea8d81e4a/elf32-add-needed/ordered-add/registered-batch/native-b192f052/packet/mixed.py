"""Compare actual grouped editors and loader decisions on one versioned i386 package."""
from pathlib import Path
import argparse, hashlib, io, json, os, shutil, struct, subprocess as sp, tarfile, tempfile

p=argparse.ArgumentParser(description=__doc__)
for n in ['repo','candidate','previous','upstream','qemu','loader','report']:
    p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--emit-inputs',type=Path,help='also materialize the exact fixture pack for the move and sentinel checks')
a=p.parse_args()
digest=lambda b:hashlib.sha256(b).hexdigest()
def observe(b):
    """Read the linked DYNAMIC and the independently mapped DYNAMIC, strings, versions and symbol names."""
    if b[:6]!=b'\x7fELF\x01\x01':raise ValueError('expected ELF32 LE')
    u=lambda off:struct.unpack_from('<I',b,off)[0]
    h=lambda off:struct.unpack_from('<H',b,off)[0]
    programs=[struct.unpack_from('<8I',b,u(28)+h(42)*i)for i in range(h(44))]
    sections=[struct.unpack_from('<10I',b,u(32)+h(46)*i)for i in range(h(48))]
    def mapped(va):
        for tag,off,addr,_,size,*_ in reversed(programs):
            if tag==1 and size and addr//4096*4096<=va<(addr+size+4095)//4096*4096:
                return off//4096*4096+va-addr//4096*4096
        raise ValueError('unmapped')
    def table(off,size):
        result=[]
        for i in range(off,off+size-7,8):
            tag,value=struct.unpack_from('<II',b,i)
            if not tag:break
            result.append((tag,value))
        return result
    def name(off,limit,idx):
        if idx>=limit:raise ValueError('name outside pool')
        return b[off+idx:b.index(0,off+idx,off+limit)].decode('latin1')
    dt=next(s for s in sections if s[1]==6)
    dynseg=next(s for s in programs if s[0]==2)
    backing=sections[dt[6]]
    linked=table(dt[4],dt[5]);runtime=table(mapped(dynseg[2]),dynseg[4]);tags=dict(runtime)
    pool=mapped(tags[5])
    def rows(t,off,lim):
        return [[tag,idx,name(off,lim,idx)]for tag,idx in t if tag in (1,15,29)]
    symbols=[]
    for s in sections:
        if s[1] not in (2,11):continue
        t=sections[s[6]]
        ns=[name(t[4],t[5],u(i))for i in range(s[4],s[4]+s[5],s[9])]
        symbols.append((s[1],ns))
    version=[]
    if 0x6ffffffe in tags:
        pos=tags[0x6ffffffe]
        for _ in range(tags[0x6fffffff]):
            ph=mapped(pos);aux=pos+u(ph+8);names=[]
            for _ in range(h(ph+2)):
                ix=mapped(aux);names.append([u(ix+8),name(pool,tags[10],u(ix+8))]);aux+=u(ix+12)
            version.append([name(pool,tags[10],u(ph+4)),names]);pos+=u(ph+12)
    return dict(linked=rows(linked,backing[4],backing[5]),mapped=rows(runtime,pool,tags[10]),symbolTableNames=symbols,mappedVersionNeeds=version)
pin='7cbfc816fe0e4441d53f39149a01c780f62cddaf:research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
with tarfile.open(fileobj=io.BytesIO(sp.check_output(['git','-C',a.repo,'show',pin])))as z:
    one,old,new=[z.extractfile(f).read()for f in ('one','old.so','both.so')]
assert digest(one)=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
cross=one.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0');assert digest(cross)=='c9a834d5edea054edaf273129ac5adecee31fbf0062ea3f48cbc79620759c445'
def change(src,updates):
    b=bytearray(src)
    for off,x in updates:struct.pack_into('<I',b,off,x)
    return bytes(b)
sources={'one':one,'both-b':cross,'busy':change(cross,[(0x4064,31)]),'allbusy':change(cross,[(0x4064,31),(0x4054,8)]),'dynbusy':change(cross,[(0x1c4,29)])}
sources['hold4']=change(sources['allbusy'],[(0x4044,42)])
if a.emit_inputs:
    a.emit_inputs.mkdir(parents=True,exist_ok=True)
    for label,data in (sources|{'old.so':old,'both.so':new}).items():(a.emit_inputs/label).write_bytes(data)
def readrows(b):
    try:return observe(b)
    except (ValueError,struct.error,IndexError,StopIteration,KeyError)as e:return {'readError':type(e).__name__+': '+str(e)}
def cmd(editor,options,source,dest):
    sentinel=b'sentinel\n';dest.write_bytes(sentinel);dest.chmod(0o640);os.utime(dest,ns=(1000000000,1000000000))
    r=sp.run([editor,*options,'--output',dest,source],capture_output=True)
    res=dict(status=r.returncode,stdout=r.stdout.decode('utf8','replace'),stderr=r.stderr.decode('utf8','replace'),mode=oct(dest.stat().st_mode&0o777),sha256=digest(dest.read_bytes()),size=dest.stat().st_size)
    if not r.returncode:res['reads']=readrows(dest.read_bytes())
    else:res['untouched']=dest.read_bytes()==sentinel and dest.stat().st_mtime_ns==1000000000 and dest.stat().st_mode&0o777==0o640
    return res
def load(t,exe):
    r={}
    for cfg in ['both','new-only','old-only']:
        for sub in ['a','b']:
            for name,body,enabled in [('VER_2',new,cfg!='old-only'),('libchoice.so',old,cfg!='new-only')]:
                f=t/sub/name;f.unlink(missing_ok=True)
                if enabled:f.write_bytes(body)
        for eager in [False,True]:
            proc=sp.run([a.qemu,'-L',t/'guest',*(['-E','LD_BIND_NOW=1']if eager else []),exe],env={'PATH':os.environ['PATH'],'LC_ALL':'C'},capture_output=True)
            r[cfg+('-eager'if eager else '-lazy')]=[proc.returncode,proc.stderr.decode('utf8','replace').replace(str(t),'<temporary>')]
    return r
editors={k:getattr(a,k).resolve()for k in ['previous','candidate','upstream']}
result=dict(editors={k:digest(p.read_bytes())for k,p in editors.items()},qemu=digest(a.qemu.read_bytes()),loader=digest(a.loader.read_bytes()),sources={},cases={})
with tempfile.TemporaryDirectory(prefix='mixed-package-native-') as tmp:
    t=Path(tmp);(t/'guest/lib').mkdir(parents=True);shutil.copy(a.loader,t/'guest/lib/ld-linux.so.2')
    for sub in ['a','b']:(t/sub).mkdir()
    for k,b in sources.items():
        src=t/'package';src.write_bytes(b);src.chmod(0o755)
        result['sources'][k]={'sha256':digest(b),'reads':readrows(b),'guest':load(t,src)}
        for editor,e in editors.items():
            for order in ['path-first','provider-first']:
                path=['--set-rpath','$ORIGIN/a'];provider=['--replace-needed','libchoice.so','VER_2']
                opts=path+provider if order=='path-first' else provider+path
                dest=t/'output';entry=cmd(e,opts,src,dest)
                if entry['status']==0:
                    # Output publication may preserve an existing nonexecutable destination mode.
                    dest.chmod(0o755)
                    if order=='path-first':entry['guest']=load(t,dest)
                assert src.read_bytes()==b
                result['cases']['/'.join([k,editor,order])]=entry
    compatibility={}
    for key in ['one','both-b','allbusy']:
        src=t/'package';src.write_bytes(sources[key]);src.chmod(0o755)
        for name,opts in {
            'set-only':['--set-rpath','$ORIGIN/a'],
            'rename-only':['--replace-needed','libchoice.so','VER_2'],
            'forced':['--force-rpath','--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','VER_2'],
            'retained-import-name':['--replace-needed','libchoice.so','choice','--set-rpath','$ORIGIN/a'],
            'different-request':['--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','absent-provider.so'],
        }.items():
            cases={k:cmd(e,opts,src,t/'output')for k,e in editors.items()}
            compatibility[key+'/'+name]=cases
            assert src.read_bytes()==sources[key]
    result['companions']=compatibility
a.report.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
