"""Run the existing and relocated FLAGS_1 rows through their actual AArch64 loader and file actions."""
import os,runpy,struct,sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parents[7]
sys.path.insert(0,str(R/'editor/tests'))
from comparison import library, run, sections
from package_options import default_library
FLAG='--no-clobber-old-sections'
OP='--no-default-lib'
F1=0x6ffffffb
STAMP=1012345678900000000
def flags(b):
    tab=next(s for s in sections(b)[2] if s[1]==6); out=[]
    for i in range(tab[4],tab[4]+tab[5],16):
        tag,v=struct.unpack_from('<QQ',b,i)
        if tag==0:return tab,out
        if tag==F1:out.append((i,v))
    raise AssertionError('missing dynamic terminator')
def snapshot(p):return p.read_bytes(),p.stat().st_mode & 0o777,p.stat().st_mtime_ns
def exercise(cpp,lean,d):
    default_library(cpp,lean,d,library,sections,run)
    old=d/'nodeflib-None.so'; b=old.read_bytes();tab,[(srcpos,oldval)]=flags(b);assert oldval==1
    dso=d/'new.so';probe=d/'load';env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
    def bind(path,kind):
        a=run([probe,path],env=env,ok=False)
        if kind=='blocked':assert a.returncode==1 and 'libz.so.1' in a.stdout
        elif kind=='private':assert a.returncode==0 and a.stdout=='private-provider\n'
        else:assert a.returncode==0 and a.stdout.startswith('1.')
        assert run([probe,path],env={**env,'LD_LIBRARY_PATH':str(d/'private')}).stdout=='private-provider\n'
    bind(old,'system')
    for name,tool in [('C++',cpp),('Lean',lean)]:
        for label,src in [('unique',old),('effective',d/'nodeflib-2048.so'),('shadowed',d/'nodeflib-0.so'),('absent',d/'nodeflib-absent.so')]:
            raw=src.read_bytes();dso.write_bytes(b'original destination');dso.chmod(0o640);os.utime(dso,ns=(STAMP,STAMP));prior=snapshot(dso)
            q=run([tool,FLAG,'--print-needed',OP,'--output',dso,src],ok=False)
            assert q.stdout==run([tool,'--print-needed',src]).stdout and src.read_bytes()==raw
            if tool==lean and label in ('shadowed','absent'):
                assert q.returncode and snapshot(dso)==prior
                print(name,label,'refused with destination bytes, mode and time preserved');continue
            assert q.returncode==0
            nt,rs=flags(dso.read_bytes());vals=[v for k,v in rs]
            assert vals=={'unique':[2049],'effective':[2049,2048],'shadowed':[2049,0],'absent':[2048]}[label]
            if label!='absent':
                expected=bytearray(raw);struct.pack_into('<Q',expected,srcpos+8,2049)
                assert dso.read_bytes()==expected
            bind(dso,'system' if label=='shadowed' else 'blocked')
            print(name,label,'values',vals,'old/new FLAGS offset',srcpos,rs[0][0],'system fallback',label=='shadowed')
            if label=='unique':
                os.utime(dso,ns=(STAMP,STAMP));before=snapshot(dso)
                run([tool,FLAG,OP,dso]);assert snapshot(dso)==before
        # The request locates the row after preceding dynamic-table replacement.
        dso.write_bytes(b'sentinel')
        p=run([tool,FLAG,'--add-needed','libm.so.6',OP,'--output',dso,old],ok=False)
        if tool==cpp:
            assert not p.returncode;new=dso.read_bytes();nt,[(newpos,value)]=flags(new)
            assert newpos!=srcpos and nt[4]!=tab[4] and value==2049
            assert struct.unpack_from('<QQ',new,srcpos)==(F1,1)
            assert 'libm.so.6' in run([tool,'--print-needed',dso]).stdout
            print(name,'existing flag moved with ADD_NEEDED',srcpos,newpos,'old/new value',1,value)
        else:
            assert p.returncode and dso.read_bytes()==b'sentinel';print(name,'changed ADD_NEEDED still refuses')
    # Source observations distinguish a declared byte on the flag bit and its neighbor.
    registered=d/'registered-base.so'
    library(registered,'unsigned char subscribed; int watch(void){return subscribed;} extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}',
            '-Wl,-z,now,--no-as-needed','-L'+str(d/'private'),'-l:libz.so.1')
    original=registered.read_bytes();tab,[(site,_)]=flags(original);rs=sections(original)[2];dy=rs.index(tab)
    entries=[]
    for sym in (x for x in rs if x[1] in (2,11)):
        names=rs[sym[6]]
        for pos in range(sym[4],sym[4]+sym[5],sym[9]):
            off=names[4]+struct.unpack_from('<I',original,pos)[0]
            if original[off:original.index(0,off)]==b'subscribed':entries.append(pos)
    assert len(entries)==2
    def watch(path):
        return int(run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).watch())',path],
                       env={**env,'LD_LIBRARY_PATH':str(d/'private')}).stdout)
    for delta in [0,1,2]:
        src=d/'registered.so';raw=bytearray(original)
        for pos in entries:struct.pack_into('<HQQ',raw,pos+6,dy,tab[3]+site+8+delta-tab[4],1)
        src.write_bytes(raw);bind(src,'system');expected=raw[site+8+delta];assert watch(src)==expected
        for tool in [cpp,lean]:
            dso.write_bytes(b'sentinel');os.utime(dso,ns=(STAMP,STAMP));before=snapshot(dso)
            p=run([tool,FLAG,'--print-needed',OP,'--output',dso,src],ok=False)
            assert 'libz.so.1' in p.stdout and src.read_bytes()==raw
            if tool==lean and delta==1:assert p.returncode and snapshot(dso)==before and 'flag changes a retained reader' in p.stderr
            else:
                assert not p.returncode;bind(dso,'blocked');assert watch(dso)==(8 if delta==1 else expected)
            print('C++' if tool==cpp else 'Lean','runtime original byte',delta,'refused' if p.returncode else str(watch(dso)))
    src=d/'composed.so';library(src,'extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}',
        '-Wl,-z,now,--no-as-needed,-soname,before.so,-rpath,/unused/stable', '-L'+str(d/'private'), '-l:libz.so.1')
    raw=src.read_bytes();sr=sections(raw)[2];dt=next(s for s in sr if s[1]==6);oldpool=sr[dt[6]]
    window=lambda x:x[oldpool[4]:oldpool[4]+oldpool[5]]
    for tool in [cpp,lean]:
        p=run([tool,FLAG,'--set-soname','replacement-long-soname.so','--set-rpath','$ORIGIN/private',OP,'--print-soname','--print-rpath','--output',dso,src])
        assert p.stdout=='before.so\n/unused/stable\n'
        assert run([tool,'--print-soname','--print-rpath',dso]).stdout=='replacement-long-soname.so\n$ORIGIN/private\n'
        assert window(dso.read_bytes())==window(raw) and flags(dso.read_bytes())[1][0][1]==2049
        bind(dso,'private')
        print('C++' if tool==cpp else 'Lean','joint changed SONAME/path/flag retains original pool, private package binding')
    # Both link-time version requirements and runtime path lookup consume the replacement.
    providers=d/'versioned';providers.mkdir()
    script=d/'exports.map';script.write_text('ZLIB_1.2.0 { global: compressBound; local: *; };')
    oldname,newname='package-original-z.so','libz.so.1'
    for name,value in [(oldname,11),(newname,29)]:
        library(providers/name,'unsigned long compressBound(unsigned long n){return '+str(value)+';}',
                '-Wl,-soname,'+name+',--version-script='+str(script))
    linked=d/'importer.so'
    library(linked,'extern unsigned long compressBound(unsigned long); const char *answer(void){unsigned long n=compressBound(100); return n==11?"original":(n==29?"replacement":"system");}',
            '-Wl,-z,now,--no-as-needed', '-L'+str(providers),'-l:'+oldname)
    packageenv={**env,'LD_LIBRARY_PATH':str(providers)}
    assert run([probe,linked],env=packageenv).stdout=='original\n'
    source=linked.read_bytes()
    ns=sections(source)[2];dyn=next(s for s in ns if s[1]==6);pool=ns[dyn[6]]
    oldbytes=lambda b:b[pool[4]:pool[4]+pool[5]]
    for tool in [cpp,lean]:
        for keep in ([],[FLAG]):
            args=[tool,*keep,'--print-needed','--replace-needed',oldname,newname]
            run([*args,'--output',dso,linked])
            assert run([probe,dso],env=env).stdout=='system\n'
            combined=run([*args,OP,'--output',dso,linked]);new=dso.read_bytes()
            assert oldname in combined.stdout and run([tool,'--print-needed',dso]).stdout==newname+'\n'
            versioned=run(['readelf','--version-info',dso]).stdout
            assert ('File: '+newname) in versioned and 'ZLIB_1.2.0' in versioned
            assert run([probe,dso],env=packageenv).stdout=='replacement\n'
            failure=run([probe,dso],env=env,ok=False)
            assert failure.returncode and newname in failure.stdout and flags(new)[1][0][1]==2049
            if keep:assert oldbytes(new)==oldbytes(source)
            print('C++' if tool==cpp else 'Lean','flagged' if keep else 'bare','versioned REPLACE + NODEFLIB old=11 resident=29 system fallback only without NODEFLIB')
    # A downstream changed operation must not publish its successful numeric predecessor.
    for tool in [cpp,lean]:
        dso.write_bytes(b'sentinel');os.utime(dso,ns=(STAMP,STAMP));before=snapshot(dso)
        p=run([tool,FLAG,'--print-needed',OP,'--add-debug-tag','--output',dso,old],ok=False)
        assert p.stdout==run([tool,'--print-needed',old]).stdout
        if tool==lean:assert p.returncode and snapshot(dso)==before and 'unsupported changed operation' in p.stderr
        else:assert not p.returncode and flags(dso.read_bytes())[1][0][1]==2049
        print('C++' if tool==cpp else 'Lean','NODEFLIB then changed DEBUG','preserved destination' if p.returncode else 'published')
    # Changing the original version-table name makes CLEAR fail before NODEFLIB.
    malformed=bytearray(source);shoff=struct.unpack_from('<Q',source,40)[0]
    stride=struct.unpack_from('<H',source,58)[0];idx=next(i for i,s in enumerate(ns) if s[1]==0x6fffffff)
    struct.pack_into('<I',malformed,shoff+idx*stride,0)
    badsrc=d/'missing-versions.so';badsrc.write_bytes(malformed)
    for tool in [cpp,lean]:
        dso.write_bytes(b'sentinel');os.utime(dso,ns=(STAMP,STAMP));before=snapshot(dso)
        args=[tool,FLAG,'--print-needed','--clear-symbol-version','compressBound']
        done=run([*args,OP,'--output',dso,badsrc],ok=False);first=run([*args,'--output',dso,badsrc],ok=False)
        assert done.returncode and (done.returncode,done.stdout,done.stderr)==(first.returncode,first.stdout,first.stderr)
        assert snapshot(dso)==before and badsrc.read_bytes()==malformed
        print('C++' if tool==cpp else 'Lean','earlier CLEAR failure preserved across NODEFLIB, destination unchanged')
    assert old.read_bytes()==b
    from nodeflib_formats import words
    four=d/'four'
    runpy.run_path(str(R/'research/compact-editor/package-options/flag-fixtures.py'))['make_sources'](four)
    for basename in ('ilp32EL','ilp32EB','lp64EL','lp64EB'):
        source=four/basename; original=source.read_bytes()
        orig,width,endian=words(original)
        [(pos,prior)]=[(pos,val) for tag,val,pos in orig if tag==F1]
        for tool in (cpp,lean):
            run([tool,FLAG,OP,'--output',dso,source]); flagged=dso.read_bytes()
            run([tool,OP,'--output',dso,source]); assert flagged==dso.read_bytes()
            bit=2048 if tool==lean else int.from_bytes((2048).to_bytes(width,sys.byteorder),endian)
            expected=prior|bit
            assert flagged==original[:pos+width]+expected.to_bytes(width,endian)+original[pos+2*width:]
            print('C++' if tool==cpp else 'Lean',basename,'bare = flagged exact operand',expected)
if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-kept-flags-') as tmp:exercise(*(Path(x).resolve() for x in sys.argv[1:]),Path(tmp))
