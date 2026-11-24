"""Check nonresident RUNPATH against original file projections and package calls."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'owner-move'))
from fixtures import build

FLAG = '--no-clobber-old-sections'
PATH = '$ORIGIN/providers'
ENV = {k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
def run(*args, ok=True, env=ENV):
    p=subprocess.run(args,capture_output=True,env=env)
    if ok and p.returncode:raise AssertionError((args,p.stderr))
    return p

def parse(b):
    pos=struct.unpack_from('<Q',b,40)[0]
    stride,count,names=struct.unpack_from('<HHH',b,58)
    rows=[struct.unpack_from('<IIQQQQIIQQ',b,pos+i*stride) for i in range(count)]
    strings=rows[names][4]
    return {b[strings+r[0]:b.index(0,strings+r[0])].decode():r for r in rows}

def section(b,row): return b[row[4]:row[4]+row[5]]

def section_symbol(b, rows, name):
    index=list(rows).index(name)
    symbols=struct.iter_unpack('<IBBHQQ',section(b,rows['.symtab']))
    [value]=[value for _,info,_,sec,value,_ in symbols if info & 15 == 3 and sec == index]
    return value

def stopped(b,q):
    rows=[]
    for row in struct.iter_unpack('<QQ',section(b,q)):
        rows.append(row)
        if row[0]==0:return rows
    raise AssertionError('unterminated DYNAMIC')

def orig(path):
    b=bytearray(path.read_bytes()); q=parse(b)['.dynamic']; n=len(stopped(b,q))
    assert n*16+16<=q[5]
    struct.pack_into('<QQQ',b,q[4]+n*16-8,133,77,99)
    path.write_bytes(b)
    return bytes(b)

def call(f, fallback=False, strong=False):
    env=dict(ENV,LD_LIBRARY_PATH=str(f.parent/'providers')) if fallback else ENV
    script="""import ctypes as c,sys
try: d=c.CDLL(sys.argv[1])
except OSError as e:
    assert 'libretention-provider.so: cannot open shared object file' in str(e),e
    print('unresolved'); raise SystemExit
print(d.bound(),d.old_pointer(),end='')
if sys.argv[2]=='True':
    d.fixed_pool.restype=c.c_long
    print('',d.fixed_pool(),end='')
"""
    return run(sys.executable,'-c',script,f,str(strong),env=env).stdout.decode().strip()

def edit(tool, flag, source, output, path=PATH):
    args=([FLAG] if flag else [])+['--set-rpath',path,'--output',output,source]
    assert not run(tool,*args).stdout
    out=output.read_bytes()
    assert run(tool,'--print-rpath',*args).stdout==run(tool,'--print-rpath',source).stdout
    assert out==output.read_bytes() and run(tool,'--print-rpath',output).stdout==path.encode()+b'\n'
    return out

def explicit_slot(path):
    b=bytearray(path.read_bytes()); rs=list(parse(b).values()); dyn=next(s for s in rs if s[1]==6)
    index=rs.index(dyn); ordinal=next(i for i,r in enumerate(stopped(b,dyn)) if r[0]==5)
    fixed=dyn[3]+16*ordinal+8
    for s in [s for s in rs if s[1] in (2,11)]:
        pool=rs[s[6]][4]
        for off in range(s[4],s[4]+s[5],s[9]):
            at=pool+struct.unpack_from('<I',b,off)[0]
            if b[at:b.index(0,at)]==b'providers':struct.pack_into('<HQQ',b,off+6,index,fixed,8)
    dest=path.with_name('registered.so')
    dest.write_bytes(b);return dest

def checks(root, lean, cpp):
    for strong in [False,True]:
        d=root/('address' if strong else 'primary');d.mkdir();build(d,strong)
        for name in (['package.so'] if strong else ['guest','package.so']):
            f=d/name; b=orig(f); src=parse(b); q=src['.dynamic'];pool=src['.dynstr']
            assert PATH.encode() not in b
            guest=name=='guest'
            before=run(f,ok=False).returncode if guest else call(f,True,strong)
            assert before==(0 if guest else ('37 1 816' if strong else '37 1'))
            if not guest: assert call(f)=='unresolved'
            print(name,'source',q[3:6],pool[3:6],before,flush=True)
            for label,tool,flag in [('lean',lean,False),('lean-flag',lean,True),('cpp',cpp,False),('cpp-flag',cpp,True)]:
                out=d/(name+'.'+label); new=edit(tool,flag,f,out); dst=parse(new)
                old=section(new,q)==section(b,q);old_pool=section(new,pool)==section(b,pool)
                changed=[k for k,r in src.items() if r[1]!=8 and section(b,r)!=section(new,r)]
                assert old==flag
                assert stopped(new,dst['.dynamic'])[-1]==(0,133)
                assert run(lean,'--print-needed',out).stdout==run(lean,'--print-needed',f).stdout
                if guest:
                    out.chmod(0o755)
                    seen=run(out,ok=False).returncode
                    assert seen==({'lean':29,'lean-flag':0,'cpp':90,'cpp-flag':0}[label])
                else:
                    seen=call(out,strong=strong)
                    wanted={'lean':'37 1','lean-flag':'37 1','cpp':'37 -1','cpp-flag':'37 0'}[label]
                    if strong:
                        wanted+=' '+({'lean':'2520','lean-flag':'2520','cpp':'-1','cpp-flag':'-2'}[label])
                    assert seen==wanted
                    assert call(out,True,strong)==seen
                if label=='lean' and not strong:
                    patched=bytearray(new)
                    patched[q[4]:q[4]+q[5]]=section(b,q)
                    restored=d/'put-back-old-table'
                    restored.write_bytes(patched);restored.chmod(0o755)
                    query=run(lean,'--print-rpath',restored,ok=False)
                    assert query.returncode and b'inconsistent dynamic string table' in query.stderr
                    result=run(restored,ok=False).returncode if guest else call(restored)
                    assert result==(0 if guest else 'unresolved')
                    print(name,'ordinary edit followed by restoring old table',result,'fresh query refused')
                if label=='lean-flag':
                    if guest:
                        assert section_symbol(b,src,'.dynamic')==q[3]==section_symbol(new,dst,'.dynamic')
                        assert dst['.dynamic'][3]!=q[3]
                        assert section_symbol(b,src,'.dynstr')==pool[3]
                        assert section_symbol(new,dst,'.dynstr')==dst['.dynstr'][3]!=pool[3]
                    assert old_pool and changed==['.symtab']
                    assert stopped(new,dst['.dynamic'])[-2][0]==29
                    assert section(new,q)[len(stopped(b,q))*16:][:16]==struct.pack('<QQ',77,99)
                print(name,label,'fixed table/pool',old,old_pool,'changed sections',changed,'active table/pool',
                      dst['.dynamic'][4], dst['.dynstr'][4], 'size',len(new), 'package',seen,flush=True)
            if strong:
                registered=explicit_slot(f);out=d/'sentinel';out.write_bytes(b'original')
                assert call(registered,True,True)==before
                for flags in ([],[FLAG]):
                    p=run(lean,*flags,'--print-rpath','--set-rpath',PATH,'--output',out,registered,ok=False)
                    assert p.returncode and p.stdout==b'\n' and b'pool placement changes observed storage' in p.stderr
                    assert out.read_bytes()==b'original'
                print('Registered original STRTAB operand rejects both placements with destination intact.')
            assert f.read_bytes()==b

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate',type=Path);parser.add_argument('upstream',type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix='patchelf-runpath-readers-') as d:
        checks(Path(d),args.candidate.resolve(),args.upstream.resolve())
