"""Compare three realizations of the same independently linked GNU package."""
from pathlib import Path
import hashlib, json, os, struct, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import packages as p

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def word(b,i):
    return struct.unpack_from('<I',b,i)[0]

def name(pool,i):
    return pool[i:pool.index(0,i)].decode()

def readers(path):
    b = path.read_bytes()
    ph,sh = struct.unpack_from('<QQ',b,32)
    ps,pn,ss,sn,si = struct.unpack_from('<HHHHH',b,54)
    pht = [struct.unpack_from('<IIQQQQQQ',b,ph+i*ps) for i in range(pn)]
    sht = [struct.unpack_from('<IIQQQQIIQQ',b,sh+i*ss) for i in range(sn)]
    names = b[sht[si][4]:sht[si][4]+sht[si][5]]
    rows = {name(names,s[0]):s for s in sht}
    def mapping(va):
        candidates = {s[2]+va-s[3] for s in pht if s[0]==1 and s[3]<=va<s[3]+s[5]}
        assert len(candidates)==1
        return candidates.pop()
    def dynamic(start,delta):
        tags = {}
        for i in range(start,start+delta,16):
            tag,n = struct.unpack_from('<QQ',b,i)
            if tag==0:
                return tags
            tags[tag] = n
        raise ValueError('unterminated DYNAMIC')
    pd = next(s for s in pht if s[0]==2)
    section = rows['.dynamic']
    t = dynamic(pd[2],pd[5])
    assert t == dynamic(section[4],section[5])
    pooloff,size = mapping(t[5]),t[10]
    assert (pooloff,size)==rows['.dynstr'][4:6]==sht[section[6]][4:6]
    ver = mapping(t[0x6ffffffe])
    assert ver == rows['.gnu.version_r'][4]
    pool = b[pooloff:pooloff+size]
    idx = [t[1],t[14],word(b,ver+4),t[29],word(b,ver+word(b,ver+8)+8)]
    return dict(pool=[pooloff,size],indices=idx,names=[name(pool,i) for i in idx],size=len(b))

def process(src,soname,expected=True):
    script = ('import ctypes as c,sys,os; a=c.CDLL(sys.argv[1]); '
              'alias=c.CDLL(sys.argv[2],mode=os.RTLD_NOLOAD|os.RTLD_NOW); assert a._handle==alias._handle; '
              'print(a.call(),*[c.c_uint16.in_dll(a,n).value for n in sys.argv[3:]])')
    proc = p.run([sys.executable,'-c',script,src,soname,*p.labels.values()],ok=expected)
    return list(map(int,proc.stdout.split())) if expected else proc

def compare(exes,root):
    src=p.build(root,'fixed')
    original=readers(src)
    original_guest=process(src,'client.so')
    assert original_guest==[17,377,387,377,403] and original['pool'][1]==435
    records={}
    path=original['names'][3]
    for label,exe in exes.items():
        results={}
        for action,argv,prefix,asked in [
            ('replace',['--replace-needed',p.old,p.new],'--print-needed',p.old),
            ('soname',['--set-soname',p.new],'--print-soname','client.so'),
            ('both',['--replace-needed',p.old,p.new,'--set-soname','newclient.so'],'--print-soname','client.so')]:
            result={}
            for keep in (False,True):
                observations=[]
                for printed in (False,True):
                    out=src.with_name('edited.so'); out.write_bytes(b'original-destination')
                    out.chmod(0o640); os.utime(out,(42,42))
                    command=[exe,*([prefix] if printed else []),*(['--no-clobber-old-sections'] if keep else []),
                             *argv,'--output',out,src]
                    x=p.run(command,ok=False)
                    assert x.stdout==(asked+'\n' if printed else ''),x
                    if x.returncode:
                        assert out.read_bytes()==b'original-destination' and out.stat().st_mtime==42
                        observations.append(dict(error=x.stderr.strip(),mode=out.stat().st_mode&0o777))
                    else:
                        seen=readers(out)
                        dep = p.old if action=='soname' else p.new
                        son = 'client.so' if action=='replace' else (p.new if action=='soname' else 'newclient.so')
                        assert seen['names']==[dep,son,dep,path,'API_1']
                        for query,value in [('--print-needed',dep),('--print-soname',son),('--print-rpath',path)]:
                            assert p.run([exe,query,out]).stdout==value+'\n'
                        dyn=p.run(['readelf','-dW',out]).stdout; ver=p.run(['readelf','-VW',out]).stdout
                        assert '[%s]'%dep in dyn and '[%s]'%son in dyn and 'File: '+dep in ver and 'Name: API_1' in ver
                        guest=process(out,son)
                        assert guest[0]==(17 if action=='soname' else 53)
                        if label!='upstream':
                            assert guest[1:]==original_guest[1:]
                        observations.append(dict(**seen,guest=guest,sha256=sha(out)))
                        if action=='replace' and label=='compact' and not keep and not printed:
                            (root/'client.so').write_bytes(out.read_bytes())
                assert observations[0]==observations[1]
                result['kept' if keep else 'ordinary']=observations[0]
            results[action]=result
        records[label]=results
    # Fresh process in a new location for each combination of client and provider.
    client=root/'client.so'; provider=root/p.new
    provider.write_bytes((src.parent/p.new).read_bytes())
    assert process(client,'client.so')==[53,*original_guest[1:]]
    provider.unlink()
    absent=process(client,'client.so',False)
    assert absent.returncode and p.new in absent.stderr and 'No such file' in absent.stderr
    (root/'wrong.map').write_text('API_2 { global: answer; local: *; };\n')
    p.run(['cc','-shared','-nostdlib','-fPIC',src.parent/'provider.c',
           '-Wl,--version-script=wrong.map,-soname,'+p.new,'-o',provider],root)
    wrong=process(client,'client.so',False)
    assert wrong.returncode and 'API_1' in wrong.stderr and 'not found' in wrong.stderr
    provider.write_bytes((src.parent/p.new).read_bytes())
    assert process(client,'client.so')==[53,*original_guest[1:]]
    return dict(native={k:sha(v) for k,v in exes.items()},source=sha(src),original=original,
                guest=original_guest,actions=records,move=['53','missing provider','missing API_1','53'])

if __name__=='__main__':
    *tools,work=sys.argv[1:]
    root=Path(work).resolve();root.mkdir()
    print(json.dumps(compare(dict(zip(['upstream','resident','growth','compact'],map(lambda x:Path(x).resolve(),tools),strict=True)),root),indent=2))
