"""Keep the DYNAMIC index and enlarge its allocated string table in existing mapped padding."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FIX = runpy.run_path(str(HERE.parent/'replay.py'))
sections = FIX['FIX']['sections']
def sha(b):
    return hashlib.sha256(b).hexdigest()

def shape(source):
    # The first PT_LOAD already maps the complete proposed field and spelling.
    ss=sections(source)
    si,head,pool=ss['.dynstr']; _,_,dyn=ss['.dynamic']
    assert dyn[6]==si and pool[3]==pool[4]
    rows={}
    for pos in range(dyn[4],dyn[4]+dyn[5],16):
        tag,val=struct.unpack_from('<QQ',source,pos)
        if tag==0: break
        assert tag not in rows
        rows[tag]=(pos+8,val)
    assert rows[5][1]==pool[3] and rows[10][1]==pool[5] and rows[29][1]==356
    old=pool[4]+rows[29][1];stop=pool[4]+pool[5]
    assert source[old:stop]==b'$ORIGIN\0' and source[stop:stop+2]==b'\0\0'
    assert not any(h[1]!=8 and h[5] and max(h[4],stop)<min(h[4]+h[5],stop+2)
                   for _,_,h in ss.values())
    phoff,=struct.unpack_from('<Q',source,32)
    stride,count=struct.unpack_from('<HH',source,54)
    programs=[struct.unpack_from('<IIQQQQQQ',source,phoff+i*stride) for i in range(count)]
    owners=[p for p in programs if p[0]==1 and p[2]<=pool[4] and stop+2<=p[2]+p[5]]
    assert len(owners)==1 and owners[0][3]-owners[0][2]==0
    return head,pool,rows,old,stop

def extend(source):
    head,pool,rows,old,stop=shape(source)
    b=bytearray(source); b[stop-1:stop+2]=b':x\0'
    for at in [head+32,rows[10][0]]: struct.pack_into('<Q',b,at,pool[5]+2)
    return bytes(b)

def widen_watch(source):
    b=bytearray(source);ss=sections(b)
    for name in ('.dynsym','.symtab'):
        sym=ss[name][2]
        strings=next(h[4] for i,_,h in ss.values() if i==sym[6])
        found=0
        for at in range(sym[4],sym[4]+sym[5],sym[9]):
            n=strings+struct.unpack_from('<I',b,at)[0]
            if b[n:b.index(0,n)]==b'watch':
                assert b[at+4]==17 and struct.unpack_from('<Q',b,at+16)[0]==1
                struct.pack_into('<Q',b,at+16,2);found+=1
        assert found==1
    return bytes(b)

def loader(file, missing=False):
    # dlsym on the handle follows the actual dependency; dladdr identifies its provider.
    script="""import ctypes as c,sys,os
h=c.CDLL(os.path.realpath(sys.argv[1])); d=c.CDLL(None)
class D(c.Structure):
 _fields_=[('file',c.c_char_p),('base',c.c_void_p),('symbol',c.c_char_p),('at',c.c_void_p)]
loc=D();assert d.dladdr(c.cast(h.answer,c.c_void_p),c.byref(loc)) and os.path.samefile(loc.file,sys.argv[2])
info=D();assert d.dladdr(c.cast(h.value,c.c_void_p),c.byref(info))
print(h.value(),c.c_uint16.in_dll(h,'watch').value,c.c_ubyte.from_address(info.base+900).value)
"""
    p=subprocess.run([sys.executable,'-c',script,file,file.parent/'libpkgdep.so'],
                     capture_output=True,text=True,env={'PATH':os.defpath},cwd=file.parent)
    if missing:
        assert p.returncode and 'libpkgdep.so' in p.stderr and 'cannot open shared object file' in p.stderr
        return 'missing libpkgdep.so'
    assert p.returncode==0,p.stderr
    return p.stdout.strip()

def replay(w,lib,sdk,readylib):
    package=w/'package';package.mkdir()
    fixture=next(src for initial,entry,hidden,src in FIX['sources'](package)
                 if initial=='client.so' and entry==0 and not hidden)
    b=widen_watch(fixture.read_bytes());assert sha(b)=='2b84d5b091d96ea0a4c40ec365025ba909bf463f95079cc1fd76bbed2583d2ad'
    for index in (33,357,363):
        initial=bytearray(b);row=shape(initial)[2][14][0]
        struct.pack_into('<Q',initial,row,index)
        (package/f'{index}.orig').write_bytes(initial)
        (package/f'{index}.out').write_bytes(extend(initial))
    initial_reads=[loader(package/k) for k in ('33.orig','33.out')]
    assert initial_reads==['37 356 0','37 356 120']
    package.rename(w/'renamed'); package=w/'renamed'
    def lean(tier,*args):
        return subprocess.run([sdk/'lean','-DwarningAsError=true','--run',*args],
                             env={'PATH':str(sdk)+':'+os.defpath,'LEAN_PATH':str(tier)},capture_output=True,text=True)
    ret={'before_rename':initial_reads}
    for idx in (33,357,363):
        s=bytearray(b);rows=shape(s)[2];struct.pack_into('<Q',s,rows[14][0],idx)
        out=extend(s)
        source=package/f'{idx}.orig';assert source.read_bytes()==s
        dest=package/f'{idx}.out';assert dest.read_bytes()==out
        observed={}
        for file in (source,dest):
            p=lean(lib,w/'Main.lean','validate',file)
            assert p.returncode==0,p.stderr
            observed[file.suffix]=loader(file)
        assert observed=={'.orig':'37 356 0','.out':'37 356 120'}
        q=lean(lib,HERE/'Check.lean',source,dest)
        assert (q.returncode==0)==(idx==33),(q.stdout,q.stderr)
        assert q.stdout.strip()=='(1, 5, 10)' if idx==33 else q.stderr.strip()=='requested path or retained symbol/string meaning changed'
        raw=q.stdout.strip() if not q.returncode else q.stderr.strip()
        result={'before':sha(s),'after':sha(out),'changed':[(i,x,y) for i,(x,y) in enumerate(zip(s,out)) if x!=y],
                'roles':raw,'observed':observed}
        pos=shape(s)[1][4]+idx
        result['soname']=[v[pos:v.index(0,pos)].decode() for v in (s,out)]
        assert result['soname']=={33:['s','s'],357:['ORIGIN','ORIGIN:x'],363:['',':x']}[idx]
        if readylib:
            test=lean(readylib,HERE/'Ready.lean',source,dest)
            assert (test.returncode==0)==(idx==33),(test.stdout,test.stderr)
            result['checkAppendReady']=test.stdout.strip() or test.stderr.strip()
        if idx==33:
            p=lean(lib,HERE/'Alternatives.lean',source,dest);assert not p.returncode,p.stderr
            result['existing']=p.stdout.splitlines()
        ret[idx]=result
    provider=package/'libpkgdep.so';provider.rename(w/'withdrawn.so')
    ret['withdrawn']=[loader(package/k,True) for k in ['33.orig','33.out']]
    return ret

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('lib',type=Path);ap.add_argument('--ready',type=Path);ap.add_argument('--sdk',type=Path,default=FIX['SDK'])
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-kept-index-') as temp:
        w=Path(temp);(w/'Main.lean').write_text('import Patchelf.Main\n')
        print(json.dumps(replay(w,a.lib.resolve(),a.sdk.resolve(),a.ready.resolve() if a.ready else None),indent=2))
