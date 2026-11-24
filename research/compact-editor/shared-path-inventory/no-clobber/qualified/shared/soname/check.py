"""Observe an existing SONAME through its consumer, its stored prefix, and its original numeric operand."""
import ctypes as c, os, runpy, struct, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PARENT=HERE.parents[2]
sys.dont_write_bytecode=True
sys.path.insert(0,str(PARENT/'nonresident-runpath'))
from packages import parse,section,stopped
A=runpy.run_path(str(PARENT/'replay.py'))
FLAG='--no-clobber-old-sections'
prog=lambda *args:subprocess.run(args,capture_output=True)
def ok(*args):return subprocess.check_output(args)
def build(src,flags=()):
    off=(0,0,0,0,0)
    for _ in range(5):
        defs=[f'-D{name}={value}' for name,value in zip(('SONAME_OFFSET','PATH_OFFSET','INTERP_OFFSET','SONAME_VA','SONAME_ORDINAL'),off)]
        ok('cc','-fuse-ld=bfd','-O2','-shared','-fPIC','-Wl,--build-id=none,-soname,libstable.so,-rpath,/old/search',
           *defs,*flags,PARENT/'package.c',HERE/'anchor.c','-ldl','-o',src)
        raw=src.read_bytes(); rs=parse(raw); pool=rs['.dynstr']; dyn=stopped(raw,rs['.dynamic'])
        ordinal=next(i for i,row in enumerate(dyn) if row[0]==14); ind=dyn[ordinal][1]
        now=pool[4]+ind,raw.index(A['PATH'],pool[4],pool[4]+pool[5]),A['origins'](src)[2],pool[3]+ind,ordinal
        if now==off:return off
        off=now
    raise AssertionError('source ordinals and compiled offsets did not converge')
def observe(src,name):
    code='''import ctypes as c, os, sys
d=c.CDLL(sys.argv[1]); d.original_operand.restype=c.c_ulong
if sys.argv[2]:
    link=c.CDLL(sys.argv[2],mode=os.RTLD_NOLOAD)
    assert c.cast(link.package_status,c.c_void_p).value==c.cast(d.package_status,c.c_void_p).value
print(d.package_status(),d.original_mapped_name(),d.original_operand())'''
    return tuple(map(int,ok(sys.executable,'-c',code,src,name).split()))
def check(cpp,lean,d):
    src=d/'input.so'; off=build(src)
    original=src.read_bytes(); rows=parse(original); dyn=rows['.dynamic']; pool=rows['.dynstr']
    val=stopped(original,dyn); original_index=val[off[4]][1]
    assert observe(src,'libstable.so')==(1,1,original_index)
    needed=ok(cpp,'--print-needed',src)
    print('old index',original_index,'old file/name VA',off[0],off[3],'DYNAMIC ordinal',off[4],'pool bytes',pool[5],'NEEDED',needed.decode().splitlines())
    for case,name in [('short','x.so'),('long','lib'+'x'*140+'.so'),('resident','package_status'),('empty','')]:
        for editor,tool,flags in [('C++ flag',cpp,[FLAG]),('Lean flag',lean,[FLAG]),('Lean ordinary',lean,[])]:
            dest=d/'out.so';options=['--set-soname',name,'--output',dest,src]
            assert ok(tool,*flags,'--print-soname',*options)==b'libstable.so\n'
            data=dest.read_bytes()
            assert ok(tool,*flags,*options)==b'' and data==dest.read_bytes()
            assert ok(cpp,'--print-soname',dest)==(os.fsencode(name)+b'\n' if name else b'')
            assert ok(cpp,'--print-needed',dest)==needed and ok(lean,'--print-needed',dest)==needed
            index=next(r[1] for r in stopped(data,parse(data)['.dynamic']) if r[0]==14)
            observed=observe(dest,name);same=section(data,pool)==section(original,pool)
            if flags:assert observed[:2]==(1,1) and same
            if flags:assert observed[2]==index==pool[5]
            elif case in ['short','long']:assert index==pool[5]
            else:assert index==section(original,pool).index(os.fsencode(name)+b'\0') or case=='empty'
            dstpool=section(data,parse(data)['.dynstr'])
            assert dstpool[original_index:original_index+13]==A['SONAME'] and original==src.read_bytes()
            print(case,editor,'old pool intact',same,'new SONAME index',index,'compiled old-file/VA/operand',observed)
    for label,edits in [('first',[(off[4],24,0)]),('two',[(len(val)-1,14,section(original,pool).index(b'package_status\0'))]),('no-path',[(next(i for i,r in enumerate(val) if r[0] in (15,29)),24,0)])]:
        raw=bytearray(original)
        for i,t,index in edits:struct.pack_into('<QQ',raw,dyn[4]+16*i,t,index)
        src.write_bytes(raw); assert observe(src,'package_status' if label=='two' else '')[0:2]==(1,1)
        for tool in [cpp,lean]:
            dest=d/'out.so';dest.write_bytes(b'sentinel')
            p=prog(tool,FLAG,'--print-soname','--set-soname','lift.so','--output',dest,src)
            assert p.stdout=={'first':b'','two':b'package_status\n','no-path':b'libstable.so\n'}[label]
            if tool==lean and label=='first':
                assert p.returncode and dest.read_bytes()==b'sentinel'
                print(label,'Lean refused after original print')
            else:
                assert not p.returncode and observe(dest,'lift.so')[0]==1
                ns=[r[1] for r in stopped(dest.read_bytes(),parse(dest.read_bytes())['.dynamic']) if r[0]==14]
                assert len(ns)==(2 if label=='two' else 1) and (label!='two' or (ns==[original_index,pool[5]] and observe(dest,'lift.so')[2]==original_index))
                print(label,'C++' if tool==cpp else 'Lean','fresh SONAME operands',ns)
        if label=='two':
            dest=d/'ordinary.so'
            assert ok(lean,'--set-soname','lift.so','--output',dest,src)==b''
            b=dest.read_bytes();fresh=parse(b);indices=[i for t,i in stopped(b,fresh['.dynamic']) if t==14]
            assert len(indices)==2 and indices[0]==original_index and indices[1]!=original_index
            print('duplicate ordinary Lean also changed only the elected last index',indices)
    syms=rows['.symtab']; names=list(rows.values())[syms[6]]; dyn_number=list(rows).index('.dynamic')
    offsets=[pos for pos in range(syms[4],syms[4]+syms[5],syms[9])
             if section(original,names)[struct.unpack_from('<I',original,pos)[0]:].split(b'\0',1)[0]==b'enrolled_soname_operand']
    [sym]=offsets
    for label,disp in [('operand',8),('tag',0)]:
        raw=bytearray(original)
        struct.pack_into('<HQQ',raw,sym+6,dyn_number,dyn[3]+16*off[4]+disp,8)
        src.write_bytes(raw); assert observe(src,'libstable.so')==(1,1,original_index)
        for tool in [cpp,lean]:
            dest=d/'out.so';dest.write_bytes(b'sentinel')
            cmd=prog(tool,FLAG,'--print-soname','--set-soname','package_status','--output',dest,src)
            assert cmd.stdout==b'libstable.so\n'
            if tool==lean and label=='operand':
                assert cmd.returncode!=0 and dest.read_bytes()==b'sentinel'
                print('registered original operand','Lean refused',cmd.stderr.decode().strip())
            else:
                assert not cmd.returncode and observe(dest,'package_status')==(1,1,pool[5])
                print('registered original',label,'C++' if tool==cpp else 'Lean','old numeric reader now',pool[5])
        assert src.read_bytes()==raw
    src.write_bytes(original)
    for name in ['package_status','q.so','']:
        opts=['--set-soname',name,'--set-rpath','/q','--set-os-abi','Linux','--set-interpreter','/new/ld']
        for tool in [cpp,lean]:
            dest=d/'out.so';p=prog(tool,FLAG,'--print-soname','--print-rpath',*opts,'--output',dest,src)
            assert p.returncode==0 and p.stdout==b'libstable.so\n/old/search\n',p
            b=dest.read_bytes();pieces,status=A['guest'](dest,off[:3]);assert status==1 and pieces[1]==A['PATH'] and section(b,pool)==section(original,pool)
            assert observe(dest,name)[:2]==(1,1) and ok(cpp,'--print-rpath',dest)==b'/q\n' and ok(cpp,'--print-os-abi',dest)==b'Linux\n'
            print('joint',name,'C++' if tool==cpp else 'Lean','old pool identical',section(b,pool)==section(original,pool),'old path',pieces[1].hex(),'called',status)
def padded(previous,lean,d):
    script=d/'gap.ld'
    script.write_text('SECTIONS { . = ALIGN(256); } INSERT AFTER .dynstr;\n')
    src=d/'shared.so';off=build(src,['-Wl,-T,'+str(script)])
    raw=bytearray(src.read_bytes()); ss=parse(raw);pool=ss['.dynstr'];end=pool[4]+pool[5]
    gap=min(s[4] for s in ss.values() if s[5] and s[4]>=end)-end
    name='/qfile';assert gap==len(name)+1 and raw[end:end+gap]==bytes(gap)
    struct.pack_into('<Q',raw,ss['.dynamic'][4]+16*off[4]+8,off[1]-pool[4]+1)
    src.write_bytes(raw);images=[]
    for tool in [previous,lean]:
        dest=d/'shared-result.so'
        assert ok(tool,FLAG,'--print-rpath','--set-rpath',name,'--output',dest,src)==b'/old/search\n'
        out=dest.read_bytes();new=parse(out)['.dynstr'];images.append(out)
        assert (new[4],new[5])==(pool[4],pool[5]+gap) and section(out,pool)==section(raw,pool)
        assert A['guest'](dest,off[:3])[1]==1 and ok(tool,'--print-rpath',dest)==name.encode()+b'\n'
    assert images[0]==images[1] and src.read_bytes()==raw
    print('existing shared RUNPATH, seven-byte gap, old pool',pool[4],pool[5],'->',new[4],new[5],'previous and candidate identical')
def dependency(cpp,lean,d):
    for key in ['LD_LIBRARY_PATH','LD_PRELOAD']: os.environ.pop(key,None)
    p=d/'pkg';p.mkdir()
    provider='libsoname-kept-provider.so'
    subprocess.run(['cc','-shared','-fPIC','-Wl,--build-id=none,-soname,'+provider,'-x','c','-','-o',p/provider],
                   input=b'int soname_provider(void){return 73;}',check=True)
    subprocess.run(['cc','-shared','-fPIC','-Wl,--build-id=none,-soname,libbefore.so,-rpath,$ORIGIN','-x','c','-',
                    '-L'+str(p),'-l:'+provider,'-o',p/'original.so'],
                   input=b'extern int soname_provider(void);int bound(void){return soname_provider();}',check=True)
    call='import ctypes as c,sys;print(c.CDLL(sys.argv[1]).bound())'
    needed=ok(cpp,'--print-needed',p/'original.so')
    assert provider.encode()+b'\n' in needed and ok(sys.executable,'-c',call,p/'original.so')==b'73\n'
    for who,tool in [('C++',cpp),('Lean',lean)]:
        out=p/(who+'.so')
        assert ok(tool,FLAG,'--set-soname','libafter.so','--output',out,p/'original.so')==b''
        assert ok(cpp,'--print-needed',out)==needed and ok(cpp,'--print-soname',out)==b'libafter.so\n'
        moved=p.rename(d/'moved'); out=moved/out.name
        assert ok(sys.executable,'-c',call,out)==b'73\n'
        (moved/provider).rename(moved/'hidden')
        dead=prog(sys.executable,'-c',call,out)
        assert dead.returncode and provider.encode()+b': cannot open shared object file' in dead.stderr
        (moved/'hidden').rename(moved/provider);moved.rename(p)
        print(who,'private dependency',provider,'after directory move 73; withdrawing it stopped loading')

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-soname-check-') as tmp:
        cpp,lean,previous=(Path(x).resolve() for x in sys.argv[1:]);d=Path(tmp)
        check(cpp,lean,d);dependency(cpp,lean,d);padded(previous,lean,d)
