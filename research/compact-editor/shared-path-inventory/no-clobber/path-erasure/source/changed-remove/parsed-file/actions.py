"""Compare the complete public file action in the same working directory."""
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(old, new):
    time = 1_000_000_000
    raw = b'raw-\xff'
    observed = [b'input', raw, b'output']
    cases = [
        ('remove', ['--remove-rpath', 'input']),
        ('retained', ['--no-clobber-old-sections', '--remove-rpath', 'input']),
        ('present-env', ['--print-needed', '--remove-rpath', 'input']),
        ('query', ['--debug', '--print-needed', 'input']),
        ('output', ['--print-needed', '--remove-rpath', '--output', 'output', 'input']),
        ('same-output', ['--output', 'output', 'input']),
        ('publish-then-missing', ['--remove-rpath', 'input', raw+b'-absent']),
        ('read-error', ['--remove-rpath', 'missing']),
        ('write-error', ['--remove-rpath', 'input']),
        ('map-read', [b'--rename-dynamic-symbols', b'map-\xfe', raw]),
        ('map-error', ['--rename-dynamic-symbols', 'absent-map', 'missing']),
    ]
    with TemporaryDirectory() as temp:
        root = Path(temp)
        folder = root/'lib'; folder.mkdir()
        subprocess.run(['cc', '-shared','-fPIC','-x','c','-','-Wl,-soname,libprivate.so','-o',str(folder/'libprivate.so')],input=b'int private_answer(void){return 73;}',check=True)
        subprocess.run(['cc','-shared','-fPIC','-Wl,-rpath,$ORIGIN/lib','-x','c','-','-L'+str(folder),'-lprivate','-o',str(root/'orig')],input=b'extern int private_answer(void); int answer(void){return private_answer();}',check=True)
        guest_code = 'import ctypes; assert ctypes.CDLL("./input").answer() == 73'
        def guest(search):
            env = dict(os.environ); env.pop('LD_LIBRARY_PATH',None)
            if search: env['LD_LIBRARY_PATH']=str(folder)
            return subprocess.run([sys.executable,'-c',guest_code],cwd=root,env=env,capture_output=True).returncode
        for name,args in cases:
            result = []
            for binary in [old,new]:
                for path in observed:
                    f = root/os.fsdecode(path)
                    if f.exists(): f.unlink()
                for path in observed[:-1]:
                    f = root/os.fsdecode(path)
                    shutil.copyfile(root/'orig',f); f.chmod(0o444 if name=='write-error' else 0o755)
                    os.utime(f, ns=(time,time))
                (root/os.fsdecode(b'map-\xfe')).write_bytes(b'answer renamedanswer\n\nstop')
                env = dict(os.environ);env.pop('PATCHELF_DEBUG',None)
                if name=='present-env': env['PATCHELF_DEBUG']=''
                if name in ('remove','retained'): assert guest(False)==0
                p=subprocess.run([binary,*args],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
                if name in ('remove','retained'): assert guest(False)!=0 and guest(True)==0
                files=[]
                for path in observed:
                    f=root/os.fsdecode(path)
                    files.append((f.read_bytes(),f.stat().st_mode,f.stat().st_mtime_ns!=time) if f.exists() else None)
                result.append((p.returncode,p.stdout,p.stderr,files))
            assert result[0]==result[1], name
            code,out,err,files=result[1]
            assert bool(code)==(name in ('publish-then-missing','read-error','write-error','map-error')),name
            if name in ('remove','retained','publish-then-missing'): assert files[0][2],name
            if name in ('read-error','write-error','map-error','query'): assert not files[0][2],name
            if name=='output': assert files[2] and not files[0][2],name
            if name in ('query','output','present-env'): assert out==b'libprivate.so\n',out
            if name=='present-env': assert err
            if name=='map-read': assert files[1][2]
            print(name,code,len(out),len(err),[f and f[2] for f in files])


if __name__ == '__main__':
    run(*map(os.path.abspath,sys.argv[1:]))
