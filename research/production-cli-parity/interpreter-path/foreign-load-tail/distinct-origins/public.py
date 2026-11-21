from pathlib import Path
import gzip,sys,subprocess,os,struct,json,hashlib
from cases import cases
d,repo,command,qemu,sysroot,lean,lower,grow=map(Path,sys.argv[1:9])
want='/packages/relocated/toolchain/lib/ld.so.1'
def call(cmd):
    p=subprocess.run(list(map(str,cmd)),capture_output=True)
    return [p.returncode,p.stdout.decode(errors='replace').strip(),p.stderr.decode(errors='replace').strip()]
def h(b):return hashlib.sha256(b).hexdigest()
install=d/'lib';install.mkdir(exist_ok=True)
for k in ['libfoo','libbar']:
    b=gzip.decompress(subprocess.check_output(['git','show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+k+'.gz'],cwd=repo))
    (install/(k+'.so')).write_bytes(b)
root=d/'root';(root/'lib').mkdir(exist_ok=True,parents=True)
for k in ['libc.so.6','ld.so.1']: (root/'lib'/k).symlink_to((sysroot/'lib'/k).resolve())
w=(root/want[1:]);w.parent.mkdir(parents=True,exist_ok=True);w.symlink_to((sysroot/'lib/ld.so.1').resolve())
def guest(file):
    file.chmod(0o755)
    return call([qemu,'-L',root,'-E','LD_LIBRARY_PATH='+str(install),file])[0]
results={}
for key,b in cases((d/'source').read_bytes()):
    f=d/key;f.write_bytes(b);r=dict(input=h(b),guest=guest(f))
    out=d/(key+'.out');out.write_bytes(b'sentinel')
    status=call([command,'--set-interpreter',want,'--output',out,f]);r['editor']=status[0];r['error']=status[2];r['preservedSentinel']=out.read_bytes()==b'sentinel'
    if status[0]==0:r['outputGuest']=guest(out);r['output']=h(out.read_bytes())
    if key.startswith('shadow'):
        out=d/(key+'.direct')
        p=subprocess.run([lean,'--run',grow,f,out],capture_output=True,env=dict(os.environ,LEAN_PATH=str(lower)))
        if not p.returncode:r['direct']=h(out.read_bytes());r['directGuest']=guest(out)
    results[key]=r
print(json.dumps(results,indent=2))
