"""Build a normal dynamically linked TLS executable and relocate its provider."""
from pathlib import Path
import hashlib, os, shutil, struct, subprocess, sys

binary, dest = map(Path, sys.argv[1:3])
link = sys.argv[3:]
dest = dest.resolve()
env = {k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
def run(args, body=None, check=True):
    return subprocess.run(args, input=body, text=True, capture_output=True, env=env, check=check)
for name,value in [('old',17),('new',29)]:
    (dest/name).mkdir()
    run(['cc','-fuse-ld=bfd','-shared','-fPIC','-Wl,-soname,libowned.so,--build-id=none',
         '-x','c','-','-o',dest/name/'libowned.so'], f'int provider(void) {{return {value};}}')
app=dest/'app'
target='$ORIGIN/new' + '/.'*54
run(['cc','-fuse-ld=bfd','-fPIE','-pie',*link,'-Wl,--build-id=none,-rpath,$ORIGIN/old',
     '-x','c','-','-L'+str(dest/'old'),'-lowned','-o',app], '''
extern int provider(void);
__thread volatile int scratch[64];
__attribute__((constructor)) static void prepare(void) {scratch[0]=3;}
int main(void) {return provider()+scratch[0]+scratch[63];}
''')
def sections(f):
    b=f.read_bytes()
    sh,=struct.unpack_from('<Q',b,40)
    step,n,shstr=struct.unpack_from('<HHH',b,58)
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*step) for i in range(n)]
    base=ss[shstr][4]
    row={b[base+s[0]:b.index(0,base+s[0])].decode():s for s in ss}
    a,t=row['.init_array'],row['.tbss']
    assert t[1]==8 and t[2]&0x400 and a[1]==14
    assert max(a[3],t[3]) < min(a[3]+a[5], t[3]+t[5])
    return tuple((x[3],x[5],x[4]) for x in (t,a,row[".dynstr"]))
assert run([app],check=False).returncode==20
print('initial',sections(app),'exit',20)
for name,opt in [('quiet',[]),('print',['--print-rpath'])]:
    out=dest/name
    shutil.copy2(app,out)
    p=run([binary,*opt,'--set-rpath',target,out])
    assert p.stdout==('$ORIGIN/old\n' if opt else '') and not p.stderr
    assert run([binary,'--print-rpath',out]).stdout==target+'\n'
    assert run([out],check=False).returncode==32
    print(name,repr(p.stdout),sections(out),hashlib.sha256(out.read_bytes()).hexdigest(),32)
assert (dest/'quiet').read_bytes()==(dest/'print').read_bytes()
(dest/'new/libowned.so').unlink()
missing = run([dest/'quiet'],check=False)
assert missing.returncode == 127 and 'libowned.so' in missing.stderr
print('withdrawn',missing.returncode)
