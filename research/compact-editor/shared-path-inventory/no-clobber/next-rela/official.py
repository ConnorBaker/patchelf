import os,sys,subprocess,runpy,hashlib,shutil
from pathlib import Path
w=Path(os.environ['TMP_REVIEW']);root=Path(os.environ['PROJECT_ROOT'])
m=runpy.run_path(str(root/'research/compact-editor/shared-path-inventory/replay.py'))
g=m['cmd'];neighbor=runpy.run_path(str(Path(__file__).with_name('neighbor.py')))['grow']
s=root/'tests/shared-rpath.c'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
d=w/'fixed';d.mkdir(exist_ok=True);shutil.copyfile(s,d/s.name)
subprocess.run(['gcc',f'-fdebug-prefix-map={d}=/tmp/patchelf-final-options.YWDr6j6L/src/tests','-fpic','-g','-O2','-c',s.name,'-o','shared-rpath.o'],cwd=d,check=True)
official=d/'libshared-rpath.so'
subprocess.run(['gcc','-fpic','-g','-O2','-Wl,--disable-new-dtags','-shared','-L.','-Wl,-rpath=a_symbol_name','-o',official,'shared-rpath.o'],cwd=d,check=True)
assert sha(official)=='bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13'
kit=d/'src';kit.mkdir(exist_ok=True);tests=d/'tests';tests.mkdir(exist_ok=True);shutil.copyfile(official,tests/official.name)
for name,tool in [('upstream',w/'upstream/patchelf'),('chosen',Path(os.environ.get('SELECTED',root/'editor/.lake/build/bin/patchelf'))),('erase',w/'erase-native'),('trial',w/'editor/.lake/build/bin/patchelf')]:
    dest=kit/'patchelf';dest.unlink(missing_ok=True);dest.symlink_to(tool)
    result=subprocess.run(['sh','-e',root/'tests/shared-rpath.sh'],cwd=tests,capture_output=True)
    assert result.returncode == int(name=='chosen') and result.stderr==b'', (name,result)
    print('unmodified script',name,result.returncode,result.stderr.decode().strip())
# Ordinary flag compositions on exactly the same official input.
for name,tool,flags in [('upstream',w/'upstream/patchelf',[]),('upstream-keep',w/'upstream/patchelf',['--no-clobber-old-sections']),
                        ('selected',Path(os.environ.get('SELECTED',root/'editor/.lake/build/bin/patchelf')),[]),('erase',w/'erase-native',[]),
                        ('erase-keep',w/'erase-native',['--no-clobber-old-sections']),('neighbor',w/'editor/.lake/build/bin/patchelf',[])]:
    for extra in [[],['--no-sort'],['--force-rpath'],['--no-sort','--force-rpath']]:
        out=d/'matrix.so'
        def edit(more):
            r=subprocess.run([tool,*flags,*extra,*more,'--set-rpath',m['LONG'],'--output',out,official],capture_output=True)
            assert r.returncode==0 and r.stderr==b'',(name,r)
            return r.stdout,out.read_bytes()
        bare,bb=edit([]); printed,pb=edit(['--print-rpath'])
        assert bare==b'' and printed==b'a_symbol_name\n' and bb==pb
        dynamic=g('readelf','-dW',out)
        expected=b'(RPATH)' if '--force-rpath' in extra else b'(RUNPATH)'
        assert expected in dynamic and g(tool,'--print-rpath',out)==m['LONG'].encode()+b'\n'
    print('fresh roles and print byte identity',name,'4/4')
for tag,src,val in [('long',official,m['LONG']),('short',official,'shrt_rpth'),('again',d/'long',m['LONG']+'__even_larger')]:
    dst=d/tag;dst.write_bytes(neighbor(src.read_bytes(),val.encode()));lines=g('strings',dst).splitlines()
    print('fixed official',tag,sha(dst),sum(m['NAME'] in l for l in lines),sum(b'XXXXXXXX' in l for l in lines),g(Path(os.environ.get('SELECTED',root/'editor/.lake/build/bin/patchelf')),'--print-rpath',dst).strip())
src=w/'both.so';asm=w/'both.S'
asm.write_text(m['ASM']+m['ASM'].replace('private_path','private_rela').replace('path_byte','rela_byte'))
o=w/'both.o';g('cc','-fPIC','-c',asm,'-o',o);k=m['pool'](official)[1]
for _ in range(4):
    g('cc','-g','-O2','-fPIC','-shared','-Wl,--disable-new-dtags,-rpath=a_symbol_name',f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{k}', '-Wl,--defsym,rela_byte=ADDR(.rela.dyn)',o,s,'-o',src)
    n=m['pool'](src)[1]
    if n==k:break
    k=n
g('objcopy','--strip-symbol=path_byte','--strip-symbol=rela_byte',src)
for n,b in [('original',src.read_bytes()),('new',neighbor(src.read_bytes(),m['LONG'].encode()))]:
    f=w/n;f.write_bytes(b)
    read="import ctypes as c,sys; lib=c.CDLL(sys.argv[1]); a,b=lib.private_path,lib.private_rela;a.restype=b.restype=c.c_void_p;print(c.string_at(a(),14).hex(),c.string_at(b(),14).hex())"
    print('same package two addresses',n,g(sys.executable,'-c',read,f).decode().strip())
