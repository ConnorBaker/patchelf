"""Run on Linux AArch64. Arguments: workdir, candidate, previous, C, controls.py."""
from pathlib import Path
import importlib.util, json, os, struct, subprocess, sys

w,cmds0,cmds1,cpp,helpers=map(lambda s:Path(s).absolute(),sys.argv[1:])
w.mkdir(exist_ok=True,parents=True)
spec=importlib.util.spec_from_file_location('first_controls',helpers); lib=importlib.util.module_from_spec(spec); spec.loader.exec_module(lib)
run, elffile = lib.execute, lib.elffile
(w/'empty.c').write_text('__attribute__((visibility("hidden"))) int package_marker(void) { return 17; }\n')
pkg=w/'pkg'; pkg.mkdir(exist_ok=True); (w/'provider.c').write_text('int patchelf_first_spelling_value(void) { return 73; }\n')
soname='libpatchelf-first-spelling.so'
assert run('gcc','-fPIC','-shared','-nostdlib',w/'provider.c','-o',pkg/soname)['rc']==0
def mixed(src,dst):
    b=bytearray(src.read_bytes()); _,(dyn,*_)=elffile(src)
    ix=next(x for x in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',b,x)[0]==10)
    struct.pack_into('<Q',b,ix+8,0);dst.write_bytes(b)
def request(exe,src,out):
    out.write_bytes(b'SENTINEL')
    result=run(exe,'--set-rpath','$ORIGIN/pkg','--output',out,src)
    if result['rc']: assert out.read_bytes()==b'SENTINEL'
    return result
def emit(p): return run(sys.executable,'-c','import ctypes,sys; ctypes.CDLL(sys.argv[1])',p)
def package(exe,src,stem):
    out=w/stem
    q=request(exe,src,out)
    if q['rc']:return {'set':q}
    obs=elffile(out)[0];assert obs['linked']['refs'][0][2]==obs['runtime']['refs'][0][2]==b'$ORIGIN/pkg'.hex()
    linked=w/(stem+'-linked')
    assert run(cpp,'--add-needed',soname,'--output',linked,out)['rc']==0
    provider=run(sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).patchelf_first_spelling_value())',linked)
    assert provider['rc']==0 and provider['stdout']=='73'
    rm=w/(stem+'-removed')
    assert run(cpp,'--remove-rpath','--output',rm,linked)['rc']==0
    miss=emit(rm);assert miss['rc']!=0 and soname in miss['stderr']
    return {'set':q,'observations':obs,'provider':provider,'without_path':miss}
result={}
for style in ('sysv','gnu','both'):
    one=w/(style+'-one');assert run('gcc','-shared','-fPIC','-nostdlib',f'-Wl,-s,--hash-style={style}',w/'empty.c','-o',one)['rc']==0
    src=w/(style+'-mixed');mixed(one,src)
    case={'source':elffile(src)[0],'sha256':lib.digest(src)}
    for name,exe in [('candidate',cmds0),('3813',cmds1),('upstream',cpp)]:case[name]=package(exe,src,f'{style}-{name}')
    assert case['candidate']['set']['rc']==case['upstream']['set']['rc']==0
    assert (case['3813']['set']['rc']==0)==(style=='gnu')
    result[style]=case
    if style!='both':continue
    # Change each elected table's bucket in isolation, leaving its companion empty.
    b=src.read_bytes();_,(ds,*_)=elffile(src)
    phoff=struct.unpack_from('<Q',b,32)[0];phnum=struct.unpack_from('<H',b,56)[0]
    def off(va):
        for i in range(phnum):
            t,_,pos,addr,_,fs,_,_=struct.unpack_from('<II6Q',b,phoff+56*i)
            if t==1 and addr<=va<addr+fs:return pos+va-addr
        raise ValueError(va)
    for pos in range(ds[4],ds[4]+ds[5],16):
        tag,va=struct.unpack_from('<QQ',b,pos)
        if tag not in (4,0x6ffffef5): continue
        base=off(va); dest=base+(8 if tag==4 else 16+8*struct.unpack_from('<I',b,base+8)[0])
        bad=bytearray(b);struct.pack_into('<I',bad,dest,1)
        src2=w/f'reachable-{tag:x}';src2.write_bytes(bad)
        q=request(cmds0,src2,w/f'reachable-{tag:x}-out')
        assert q['rc']!=0
        result[f'reachable-{tag:x}']=q
# The compiler default has startup and relocations to externally named symbols.
default=w/'default';assert run('gcc','-shared','-fPIC','-Wl,-s',w/'empty.c','-o',default)['rc']==0
result['compiler-default']=elffile(default)[0]
(w/'init.s').write_text('''.section .text
.globl package_init
.hidden package_init
.type package_init,%function
package_init:
  mov x0, #1
  adr x1, marker
  mov x2, #12
  mov x8, #64
  svc #0
  ret
marker:
.ascii "PACKAGE_INIT"
.section .note.GNU-stack,"",%progbits
''')
ini=w/'init';assert run('gcc','-fPIC','-shared','-nostdlib','-Wl,-s,-init,package_init',w/'init.s','-o',ini)['rc']==0
ini0=w/'init-mixed';mixed(ini,ini0)
ic=w/'init-c'; elected=emit(ini0); qr=request(cpp,ini0,ic); output=emit(ic)
assert qr['rc']==0 and elected['stdout']==output['stdout']=='PACKAGE_INIT'
refusal=request(cmds0,ini0,w/'init-candidate'); assert refusal['rc']!=0
result['initializer']={'original':elected,'upstream':qr,'upstream_loaded':output,'candidate':refusal}
(w/'styles.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS')
