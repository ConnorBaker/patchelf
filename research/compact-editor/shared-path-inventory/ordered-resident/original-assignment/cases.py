from pathlib import Path
import struct,subprocess,sys,os,shutil
d=Path(sys.argv[1]);tool=d/'selected';p=d/'cases';p.mkdir(exist_ok=True)
def run(args,body=None,ok=True):
    return subprocess.run(args,input=body,text=True,capture_output=True,check=ok,env={k:v for k,v in os.environ.items() if k not in ('PATCHELF_DEBUG','LD_PRELOAD','LD_LIBRARY_PATH')})
def lib(name,body,*flags):
    run(['cc','-fuse-ld=bfd','-nostdlib','-fPIC','-shared','-Wl,--build-id=none,-z,max-page-size=4096',
         '-x','c','-','-x','none',*flags,'-o',p/name],body)
old='libfirst.so';new='lib'+'g'*200+'.so'
(p/'exports.map').write_text('RELOC_1 {global: value; local: *;};')
for name,val in [(old,17),(new,29)]:
    lib(name,f'int value(void){{return {val};}}',f'-Wl,-soname,{name},--version-script={p}/exports.map')
def make(k):
    lib('input.so', f'extern int value(void); __attribute__((used)) static const char lookup[{k}]={{42}}; int get(void){{return value();}}', f'-L{p}','-lfirst','-Wl,-rpath,$ORIGIN')
def roend():
    b=(p/'input.so').read_bytes()
    ph,=struct.unpack_from('<Q',b,32);s,n=struct.unpack_from('<HH',b,54)
    loads=[struct.unpack_from('<IIQQQQQQ',b,ph+i*s) for i in range(n)]
    return [(x[2],x[5],x[6]) for x in loads if x[0]==1]
make(32)
end=roend()[0][1]
print('base',end,roend())
for delta in [0,8,16,24,32,40,48,256,384,1024]:
    n=32+4096-end-delta
    make(n)
    out=p/'out.so'
    rc=run([tool,'--replace-needed',old,new,'--output',out,p/'input.so'],ok=False)
    print(n,roend(),rc.returncode,len((p/'input.so').read_bytes()),out.stat().st_size if rc.returncode==0 else rc.stderr.strip())
    if rc.returncode==0 and out.stat().st_size>(p/'input.so').stat().st_size:
        shutil.copy2(p/'input.so',p/'grown.so');shutil.copy2(out,p/'grown-out.so')
        break
make(8);shutil.copy2(p/'input.so',p/'short.so')
# The provider and subsidiary names are embedded in the dynamic tag and host version check.
if (p/'grown.so').exists():
    run(['cc','-x','c','-','-o',p/'load','-ldl'],'''#include <dlfcn.h>
#include <stdio.h>
int main(int n, char **v) {void* h=dlopen(v[1],RTLD_NOW); if(!h){puts(dlerror());return 1;}
  printf("%d\\n",((int(*)(void))dlsym(h,"get"))());}''')
    print(run([p/'load',p/'grown.so']).stdout,run([p/'load',p/'grown-out.so']).stdout)
(p/'new').write_text(new)
assert (p/'grown.so').exists()
for src in ['short','grown']:
    base=p/(src+'.so')
    assert run([p/'load',base]).stdout=='17\n'
    prior=None
    for exe in [tool,d/'trial']:
        for printed in [False, True]:
            target=p/(src+'-actual.so')
            shutil.copyfile(base,target)
            result=run([exe,*(['--print-needed'] if printed else []),'--replace-needed',old,new,target])
            assert result.stdout==(old+'\n' if printed else '') and not result.stderr
            assert run([exe,'--print-needed',target]).stdout==new+'\n'
            assert f'[{new}]' in run(['readelf','-dW',target]).stdout
            versions=run(['readelf','-VW',target]).stdout
            assert f'File: {new} ' in versions and 'Name: RELOC_1' in versions
            assert run([p/'load',target]).stdout=='29\n'
            if prior is not None: assert target.read_bytes()==prior
            prior=target.read_bytes()
    provider=p/new; hidden=p/'withdrawn'
    provider.rename(hidden)
    try:
        assert run([p/'load',target],ok=False).returncode!=0
        assert run([p/'load',base]).stdout=='17\n'
    finally:
        hidden.rename(provider)
    from hashlib import sha256
    print(src,base.stat().st_size,len(prior),sha256(base.read_bytes()).hexdigest(),sha256(prior).hexdigest())
