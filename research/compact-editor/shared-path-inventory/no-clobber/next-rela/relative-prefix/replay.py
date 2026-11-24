"""Run four by-value native commands on the official input and linked package controls."""
from pathlib import Path
from hashlib import sha256
import ctypes, os, re, runpy, shutil, struct, subprocess as sp, sys

project=Path(os.environ['PROJECT_ROOT'])
w=Path(os.environ['TMP_REVIEW'])
here=Path(__file__).resolve().parent
tools=dict(upstream=w/'upstream/patchelf',selected=w/'selected-native',relr=w/'relr-native',keep=w/'keep-native')
base=runpy.run_path(str(project/'research/compact-editor/shared-path-inventory/replay.py'))
long=base['LONG']
stock=w/'stock.so'
def run(*args,check=True,cwd=w):
    return sp.run(args,cwd=cwd,capture_output=True,check=check)
def cmd(*args,**kw): return run(*args,**kw).stdout
def digest(p): return sha256(p.read_bytes()).hexdigest()
def sections(path):
    raw=path.read_bytes()
    ss=base['sections'](raw)[2]
    names=ss[struct.unpack_from('<H',raw,62)[0]][4]
    return {raw[names+s[0]:raw.index(0,names+s[0])].decode():s for s in ss}
def roles(src,out,path):
    text=cmd('lean','--run',here.parent/'predecessor/Read.lean',src,out,path).decode().splitlines()
    return tuple(line.split(' ')[-1] for line in text),text
def dso(path):
    return int(cmd(sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).foo())',path))
def edit(tool,path,src,out):
    run(tool,'--set-rpath',path,'--output',out,src)
    printed=w/'with-print.so'
    assert cmd(tool,'--print-rpath','--set-rpath',path,'--output',printed,src)==cmd(tool,'--print-rpath',src)
    assert printed.read_bytes()==out.read_bytes()
    assert cmd(tool,'--print-rpath',out).strip()==path.encode()
def official():
    assert digest(stock)=='bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13'
    print('stock',digest(stock),base['pool_inventory'](stock))
    for label,tool in tools.items():
        s=w/(label+'-official'); (s/'src').mkdir(parents=True,exist_ok=True); (s/'tests').mkdir(exist_ok=True)
        (s/'src/patchelf').unlink(missing_ok=True);(s/'src/patchelf').symlink_to(tool)
        shutil.copyfile(stock,s/'tests/libshared-rpath.so')
        shutil.copy2(project/'tests/shared-rpath.sh',s/'tests/shared-rpath.sh')
        result=run('./shared-rpath.sh',cwd=s/'tests',check=False)
        assert (result.returncode==0)==(label!='selected'),(label,result)
        print('official',label,digest(tool),result.returncode)
        for stage,src,path in [('long',stock,long),('short',stock,'shrt_rpth'),('again',w/(label+'long'),long+'__even_larger')]:
            out=w/(label+stage);edit(tool,path,src,out)
            lines=cmd('strings',out).splitlines()
            counts=(sum(base['NAME'] in x for x in lines),sum(b'XXXXXXXX' in x for x in lines))
            assert counts==((4,stage=='again') if label=='selected' else (3,stage=='again')),(label,stage,counts)
            current=sections(out); before=sections(stock)
            assert all(r[5]==current[n][5] and stock.read_bytes()[r[4]:r[4]+r[5]]==out.read_bytes()[current[n][4]:current[n][4]+r[5]]
                       for n,r in before.items() if n.startswith('.debug') or n=='.strtab')
            for args in [('readelf','-rW',out),('readelf','-dW',out),('nm','-D',out)]: run(*args)
            assert dso(out)==0
            _,reading=roles(src,out,path)
            if label!='upstream': assert all('false' not in x for x in reading),reading
            ranges=sorted((x[4],x[4]+x[5]) for x in current.values() if x[5] and x[1]!=8)
            assert all(a[1]<=b[0] for a,b in zip(ranges,ranges[1:]))
            print(stage,label,counts,'pool/rela',hex(current['.dynstr'][4]),hex(current['.rela.dyn'][4]),
                  'relr', '.relr.dyn' in current, '/'.join(reading))
def package():
    assembly=w/'private.S'
    text=base['ASM']
    for func,sym in [('private_rela','rela_byte'),('private_second','second_byte'),('private_late','late_byte'),('private_plt','plt_byte')]:
        text+=base['ASM'].replace('private_path',func).replace('path_byte',sym)
    assembly.write_text(text);cmd('cc','-fPIC','-c',assembly,'-o','private.o')
    for name,value in [('a_symbol_name',23),('new-provider',47),('new-provider-at-a-longer-path',53)]:
        dest=w/name;dest.mkdir(exist_ok=True)
        (w/'provider.c').write_text(f'int supplied(void){{return {value};}}\n')
        cmd('cc','-fPIC','-shared','-Wl,-soname,libprobe.so','provider.c','-o',dest/'libprobe.so')
    (w/'client.c').write_text('int a_symbol_name; extern int supplied(void); int foo(void){return a_symbol_name+supplied();}\n')
    src=w/'client.so';idx=0;late=0
    for _ in range(6):
        cmd('cc','-fPIC','-shared','-Wl,--disable-new-dtags,-rpath=a_symbol_name',f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{idx}',
            '-Wl,--defsym,rela_byte=ADDR(.rela.dyn)','-Wl,--defsym,second_byte=ADDR(.rela.dyn)+24',f'-Wl,--defsym,late_byte=ADDR(.rela.dyn)+{late}',
            '-Wl,--defsym,plt_byte=ADDR(.rela.plt)','private.o','client.c','-La_symbol_name','-lprobe','-o',src)
        dys=sections(src)['.dynamic']; raw=src.read_bytes()
        n=next(v for t,v in struct.iter_unpack('<QQ',raw[dys[4]:dys[4]+dys[5]]) if t==0x6ffffff9)*24
        k=base['pool'](src)[1]
        if (k,n)==(idx,late):break
        idx,late=k,n
    cmd('objcopy','--strip-symbol=path_byte','--strip-symbol=rela_byte','--strip-symbol=second_byte','--strip-symbol=late_byte','--strip-symbol=plt_byte',src)
    probe="""import ctypes as c,sys
l=c.CDLL(sys.argv[1],mode=int(sys.argv[2])); print(l.foo())
for n in ['private_path','private_rela','private_second','private_late','private_plt']:
 f=getattr(l,n);f.restype=c.c_void_p; print(c.string_at(f(),14).hex())"""
    def read(path):
        a,b=[cmd(sys.executable,'-c',probe,path,str(mode)).decode().split() for mode in (os.RTLD_NOW,os.RTLD_LAZY)]
        assert a==b;return a
    before=read(src); assert before[0]=='23';print('source package',before)
    for label,tool in tools.items():
        out=w/(label+'linked.so');edit(tool,'$ORIGIN/new-provider',src,out)
        after=read(out); assert after[0]=='47'
        matches=[a==b for a,b in zip(before[1:],after[1:])]
        print('new package',label,after[0],'path/first-RELA/second-RELA/nonrelative/PLT retained',matches)
        if label=='keep': assert matches==[True,True,True,False,True]
        again=w/(label+'again.so');edit(tool,'$ORIGIN/new-provider-at-a-longer-path',out,again)
        repeated=read(again);assert repeated[0]=='53'
        print('repeat package',label,repeated[0],'original getters',[a==b for a,b in zip(before[1:],repeated[1:])])
    # An independently declared ELF object makes the formerly private byte visible.
    original=bytearray(src.read_bytes()); rows=base['sections'](original)[2]
    dynsym=next(t for t in rows if t[1]==11); rel=sections(src)['.rela.dyn']; index=rows.index(rel)
    rec=base['pool'](src)[3]; struct.pack_into('<HQQ',original,rec+6,index,rel[3]+late,14)
    owner=w/'declared.so';owner.write_bytes(original)
    read_decl="import ctypes as c,sys;print(bytes((c.c_ubyte*14).in_dll(c.CDLL(sys.argv[1]),'a_symbol_name')).hex())"
    expected=cmd(sys.executable,'-c',read_decl,owner)
    for label,tool in tools.items():
        out=w/(label+'declared.so');out.unlink(missing_ok=True)
        result=run(tool,'--set-rpath','$ORIGIN/new-provider','--output',out,owner,check=False)
        assert not result.returncode or not out.exists()
        same=cmd(sys.executable,'-c',read_decl,out)==expected if out.exists() else None
        print('registered',label,'exit',result.returncode,'old bytes',same,*result.stderr.decode().strip().splitlines())
        if label=='keep': assert same
def nix():
    kit=here.parent.parent/'reback/store-references'
    store=Path('/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1')
    scanner=Path(os.environ['NIX_SCANNER']); print('scanner',digest(scanner))
    newdir='relocated-'+'n'*80; (w/newdir).mkdir(exist_ok=True)
    (w/'provider.c').write_text('const char *zlibVersion(void){return "relocated-61";}\n')
    cmd('cc','-shared','-fPIC','-Wl,-soname,libz.so.1','provider.c','-o',w/newdir/'libz.so.1')
    cmd('cc',kit/'consumer.c','-o','consume','-ldl')
    (w/'importer.c').write_text((kit/'package.c').read_text()+'\nint a_symbol_name;\n')
    for suffix in ['',':a_symbol_name']:
        old=str(store/'lib')+suffix
        cmd('cc','-shared','-fPIC','-O2','-fuse-ld=bfd',f'-Wl,--build-id=none,--disable-new-dtags,-rpath,{old}',
            'importer.c',f'-L{store}/lib','-l:libz.so.1','-o','importer.so')
        for label,tool in [('source',None),*tools.items()]:
            out=w/'importer.so'
            if tool:
                out=w/'redirected.so';edit(tool,'$ORIGIN/'+newdir,w/'importer.so',out)
            val,provider=cmd('./consume',out).decode().splitlines()
            assert Path(provider).resolve()==((w/newdir if tool else store/'lib')/'libz.so.1').resolve()
            key=store.name[:32]
            offsets=[m.start() for m in re.finditer(key.encode(),out.read_bytes())]
            refs=cmd(scanner,out,store.name,'11111111111111111111111111111111-absent').decode().split()
            assert refs==([key] if offsets else [])
            assert bool(offsets)==(not tool or bool(suffix and label=='upstream'))
            print('Nix',bool(suffix),label,offsets,refs,val)
def abi():
    (w/'versioned.c').write_text('extern int puts(const char *); int a_symbol_name; int foo(void){return puts("ordinary library") < 0;}')
    cmd('cc','-fuse-ld=bfd','-shared','-fPIC','-g','versioned.c','-Wl,--disable-new-dtags,-rpath=a_symbol_name','-o','versioned.so')
    assert cmd(sys.executable,'-c','import ctypes,sys;assert ctypes.CDLL(sys.argv[1]).foo()==0',w/'versioned.so')==b'ordinary library\n'
    for mode in ['normal','ignore-version']:
        out=w/(mode+'.so')
        result=run('lean','--run',here/'Probe.lean',mode,w/'versioned.so',out,check=False)
        if mode=='normal':
            assert result.returncode and b'versioned DSO' in result.stderr
        else:
            assert not result.returncode
            loader=run(sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',out,check=False)
            assert loader.returncode and b'DT_RELR without GLIBC_ABI_DT_RELR dependency' in loader.stderr
        print('linked libc and GLIBC_2.17',mode, result.stderr.decode().strip() if result.returncode else loader.stderr.decode().strip().splitlines()[-1].split(': ')[-1])
    source=bytearray(stock.read_bytes()); s=sections(stock)['.rela.dyn']
    off,info,addend=struct.unpack_from('<QQQ',source,s[4])
    ph=struct.unpack_from('<Q',source,32)[0]; n=struct.unpack_from('<H',source,56)[0]
    load=next(row for row in (struct.unpack_from('<II6Q',source,ph+56*i) for i in range(n))
              if row[0]==1 and row[3]<=off<row[3]+row[5])
    where=load[2]+off-load[3]
    assert struct.unpack_from('<Q',source,where)[0]==addend
    struct.pack_into('<Q',source,where,addend+8)
    wrong=w/'different-backing.so';wrong.write_bytes(source)
    assert dso(wrong)==0
    result=run('lean','--run',here/'Probe.lean','normal',wrong,w/'wrong-out.so',check=False)
    assert result.returncode and b'implicit addend' in result.stderr
    print('original with different implicit word returns 0; conversion',result.stderr.decode().strip())
official();package();nix();abi()
