from pathlib import Path
import hashlib, os, shutil, struct, subprocess, sys
root, exe = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
def dynamic(f):
    b = f.read_bytes()
    shoff = struct.unpack_from('<Q', b, 40)[0]
    width, count = struct.unpack_from('<HH', b, 58)
    return next((q[4], q[5]) for i in range(count)
                if (q := struct.unpack_from('<IIQQQQIIQQ', b, shoff+i*width))[1] == 6)
def run(*argv, env=None):
    return subprocess.run(argv, cwd=root, env=env, capture_output=True, check=True)
for file in ['guest','package.so']:
    original = root/file
    offset, length = dynamic(original)
    raw = original.read_bytes()
    print(file,hashlib.sha256(raw).hexdigest(),'original range',offset,length)
    for i, path in enumerate(('providers/../providers','$ORIGIN/providers')):
        f = root/(file+f'.publish{i}')
        for dbg in [False,True]:
            shutil.copyfile(original,f)
            f.chmod(0o755)
            ctx = os.environ.copy()
            ctx.pop('LD_LIBRARY_PATH',None)
            ctx.pop('PATCHELF_DEBUG',None)
            if dbg: ctx['PATCHELF_DEBUG']='1'
            result=run(exe,'--no-clobber-old-sections','--set-rpath',path,f,env=ctx)
            assert (b'writing ' in result.stderr)==dbg and not result.stdout
            out=f.read_bytes()
            assert out!=raw and out[offset:offset+length]==raw[offset:offset+length] and dynamic(f)[0]!=offset
            assert run(exe,'--print-rpath',f,env=ctx).stdout==path.encode()+b'\n'
            if file=='guest':
                assert run(f,env=ctx).returncode==0
                value='exit 0'
            else:
                code='import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); print(l.bound(),l.old_pointer())'
                got=run(sys.executable,'-B','-c',code,f,env=ctx).stdout
                assert got==b'37 1\n'
                value=got.decode().strip()
            print(path,'diagnostics',dbg,'moved to',dynamic(f)[0], 'consumer',value)
        f.unlink()
