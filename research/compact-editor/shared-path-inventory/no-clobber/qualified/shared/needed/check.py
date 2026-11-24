"""Compare active names, compiled numeric readers and binding after a package move."""
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]/'nonresident-runpath'))
from packages import parse,section,stopped

OLD='prefix-libvalue.so'
NEW='libvalue.so'
OTHER='pkg_value'
FLAG='--no-clobber-old-sections'

def run(*cmd):
    return subprocess.run(cmd,capture_output=True,env={'LC_ALL':'C','PATH':os.defpath})
def ok(*cmd):
    p=run(*cmd)
    assert p.returncode==0 and not p.stderr,(cmd,p.stderr)
    return p.stdout.decode()

def observe(b):
    sec=parse(b)
    pool=section(b,sec['.dynstr'])
    fn=lambda i:pool[i:pool.index(0,i)].decode()
    needed=[(fn(i),i) for t,i in stopped(b,sec['.dynamic']) if t==1]
    row=sec['.gnu.version_r']
    offset=row[4];versions=[]
    for _ in range(row[7]):
        _,_,i,_,n=struct.unpack_from('<HHIII',b,offset)
        versions.append((fn(i),i,offset+4))
        if n==0:break
        offset+=n
    return needed,versions,pool

def build(d, soname=False):
    providers=d/'providers';providers.mkdir()
    version=d/'exports';version.write_text('VALUE_1 { global: pkg_value; local: *; };')
    src=d/'provider.c'
    for name,value in [(OLD,17),(NEW,29),(OTHER,37),('X'+NEW,41)]:
        src.write_text('int pkg_value(void){return %d;}\n'%value)
        ok('cc','-shared','-fPIC',f'-Wl,--build-id=none,-soname,{name},--version-script={version}',src,'-o',providers/name)
    app=d/'original'
    at=0
    for _ in range(4):
        ok('cc','-fPIE','-pie','-fuse-ld=bfd',f'-DVERSION_OPERAND={at}','-Wl,--build-id=none,--hash-style=gnu,-rpath,$ORIGIN/providers',
           *(['-Wl,-soname,before-name.so'] if soname else []),HERE/'anchor.c','-L'+str(providers),'-l:'+OLD,'-o',app)
        new,=[k for n,i,k in observe(app.read_bytes())[1] if n==OLD]
        if new==at:break
        at=new
    else:raise AssertionError('version-field offset did not converge')
    return app,providers,at

def inputs(b):
    sm=parse(b);q=sm['.dynamic'];n=stopped(b,q);needed=observe(b)[0];idx=dict(needed)[OLD]
    start=next(k for k,(t,i) in enumerate(n) if t==1 and i==idx)
    end=len(n)-1;pool=observe(b)[2];extra=pool.index(OTHER.encode()+b'\0')
    assert q[5]>=(end+2)*16
    yield 'suffix',b,[(OLD,NEW)]
    yield 'resident',b,[(OLD,OTHER)]
    yield 'repeat-key',b,[(OLD,'wrong'),(OLD,NEW)]
    for label,i,j in [('suffix-then-append',idx,extra),('append-then-suffix',extra,idx),('two-suffixes',idx,idx)]:
        raw=bytearray(b)
        for k,v in [(start,i),(end,j),(end+1,0)]:
            struct.pack_into('<QQ',raw,q[4]+16*k,1 if k!=end+1 else 0,v)
        yield label,bytes(raw),[(OLD,NEW),(OTHER,NEW)]
        if label=='suffix-then-append':
            yield 'suffix-of-new-entry',bytes(raw),[(OLD,'X'+NEW),(OTHER,NEW)]

def execute(tool,d):
    src,providers,at=build(d)
    raw=src.read_bytes()
    for label,b,pairs in inputs(raw):
        src.write_bytes(b)
        old,versions,pool=observe(b)
        before=ok(src).strip()
        sub=dict(pairs)
        old_idx=next(i for n,i,_ in versions if n==OLD)
        assert before=='needed '+' '.join(str(i) for _,i in old)+f' version {old_idx} provider '+('37' if label=='append-then-suffix' else '17'),(label,before)
        # Each original package successfully bound before substitution. Physical numeric readers
        # distinguish three algorithms on identical resulting dependency spellings.
        stage=d/'stage';stage.mkdir();(stage/'providers').mkdir()
        for n in {v for _,v in pairs}:
            if (providers/n).exists():shutil.copyfile(providers/n,stage/'providers'/n)
        out=stage/'guest';args=[arg for pair in pairs for arg in ('--replace-needed',*pair)]
        assert ok(tool,FLAG,*args,'--output',out,src)==''
        data=out.read_bytes()
        repeated=stage/'again';assert ok(tool,FLAG,*args,'--output',repeated,out)=='' and repeated.read_bytes()==data
        assert ok(tool,'--print-needed',FLAG,*args,'--output',out,src)=='\n'.join(n for n,_ in old)+'\n' and data==out.read_bytes()
        active,vnow,pnew=observe(data)
        assert [n for n,_ in active]==[sub.get(n,n) for n,_ in old]
        assert [n for n,_,_ in vnow]==[sub.get(n,n) for n,_,_ in versions]
        assert pnew.startswith(pool) and section(data,parse(b)['.dynstr'])==pool
        out.chmod(0o755);moved=stage.rename(d/'moved');out=moved/'guest'
        got=ok(out).strip()
        record=struct.unpack_from('<I',data,at)[0]
        target=next(i for n,i,_ in vnow if n==sub[OLD])
        assert record==target
        assert got.startswith('needed '+' '.join(str(i) for _,i in active)+f' version {target} provider '),(label,got)
        selected=[(n,i) for n,i in active if n!='libc.so.6']
        assert got.endswith('provider '+str({NEW:29,OTHER:37,'X'+NEW:41}[selected[0][0]])),(label,got)
        (moved/'providers'/sub[OLD]).unlink()
        assert run(out).returncode==127
        print(label,len(pool),len(pnew),[i for n,i in old if n!='libc.so.6'],[i for _,i in selected],target,got,sep=' | ')
        shutil.rmtree(moved)

if __name__=='__main__':
    for tool in sys.argv[1:]:
        with TemporaryDirectory() as temp:execute(Path(tool).resolve(),Path(temp))
