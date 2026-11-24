"""Exercise successful, refused and partial writes on disposable copies of Nix hello."""
import hashlib
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

def check(native, src, upstream=False):
    old=src.read_bytes()
    print("native",hashlib.sha256(native.read_bytes()).hexdigest(),"source",hashlib.sha256(old).hexdigest())
    assert old[7]==0
    changed=old[:7]+bytes([3])+old[8:]
    env=dict(os.environ);env.pop('PATCHELF_DEBUG',None);env['LC_ALL']='C'
    def run(*argv,pre=None):
        return subprocess.run(argv,capture_output=True,env=env,preexec_fn=pre)
    original=run(src)
    assert not original.returncode
    with TemporaryDirectory(prefix='patchelf-abi-file-') as tmp:
        f=Path(tmp)/'hello'
        for flag in [[],['--no-clobber-old-sections']]:
            for case in ['write','permission','short-write']:
                if f.exists(): f.chmod(0o755)
                f.write_bytes(old);f.chmod(0o555 if case=='permission' else 0o755)
                if case=='permission' and os.geteuid()==0:continue
                def limit():
                    signal.signal(signal.SIGXFSZ,signal.SIG_IGN)
                    resource.setrlimit(resource.RLIMIT_FSIZE,(1024,1024))
                q=run(native,*flag,'--set-os-abi','Linux',f,pre=limit if case=='short-write' else None)
                data=f.read_bytes()
                if case=='write':
                    assert q.returncode==0 and not q.stderr and data==changed
                    assert run(native,'--print-os-abi',f).stdout==b'Linux\n'
                    after=run(f)
                    assert (after.returncode,after.stdout,after.stderr)==(original.returncode,original.stdout,original.stderr)
                else:
                    assert q.returncode==1 and q.stderr.startswith(b'patchelf:')
                    if upstream:
                        want=b'open: Permission denied' if case=='permission' else b'write: File too large'
                        assert q.stderr==b'patchelf: '+want+b'\n'
                    else:
                        assert str(f).encode() in q.stderr
                    assert data==(old if case=='permission' else changed[:1024])
                assert not q.stdout
                print('flag',bool(flag),case,'rc',q.returncode,'bytes',len(data),'ABI',data[7],
                      'diagnostic',repr(q.stderr.decode().replace(str(f),'<file>').strip()))
    assert src.read_bytes()==old

if __name__=='__main__':
    native,src,*rest=[Path(a).resolve() for a in sys.argv[1:]]
    check(native,src)
    if rest:
        [cpp]=rest
        check(cpp,src,True)
