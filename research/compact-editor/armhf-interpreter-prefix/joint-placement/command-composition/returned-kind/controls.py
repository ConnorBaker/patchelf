"""Exercise the ordinary VM Main with the frozen POSIX writer and its generated FFI wrapper."""
from pathlib import Path
import subprocess


def exercise(sdk, work, env, source, sha):
    # Recreate the unextended alternative Main from its verified source prefix.
    src=(work/'Main.lean').read_text()
    normal=src.removeprefix('import Digits4096\n').split('private def previousChange',1)[0]
    (work/'Normal.lean').write_text(normal)
    (work/'output.c').write_bytes(source('editor/Editor/output.c'))
    subprocess.run([sdk/'lean','-DwarningAsError=true','-c','extern.c','Editor/Output.lean'],cwd=work,env=env,check=True)
    subprocess.run(['cc','-shared','-fPIC','-I',sdk.parent/'include','extern.c','output.c','-o','output.so'],
                   cwd=work,env=env,check=True)
    def run(name, data, args, expected, after):
        f,out=work/'input',work/'out'
        f.write_bytes(data)
        out.write_bytes(b'sentinel')
        result=subprocess.run([sdk/'lean','--load-dynlib='+str(work/'output.so'),'--run','Normal.lean',
                               *args,'--output',out,f],cwd=work,env=env,capture_output=True)
        observation=(result.returncode,result.stdout,result.stderr,out.read_bytes())
        assert observation==(*expected,after),(name,observation[:3])
        assert f.read_bytes()==data
        return dict(case=name,source=sha(data),dest=sha(after),status=result.returncode,
                    stdout=result.stdout.decode(),stderr=result.stderr.decode())
    report=[]
    sample=source('tests/no-rpath-prebuild/no-rpath-armhf')
    flags=['--print-os-abi','--set-os-abi','Linux']
    def changed(data):
        return data[:7]+b'\x03'+data[8:]
    for end in [1,2]:
        for kind in [2,3]:
            b=bytearray(64)
            b[:7]=b'\x7fELF'+bytes((2,end,1))
            b[16:18]=kind.to_bytes(2,'big' if end==2 else 'little')
            report.append(run(f'kind-{kind}-endian-{end}',bytes(b),flags,(0,b'System V\n',b''),changed(b)))
    report.append(run('real-armhf-exec',sample,[*flags,'--print-soname'],(0,b'System V\n',b''),changed(sample)))
    for name,data,opts,printed,error in [
            ('ident',b'ELF',flags,b'','invalid ELF identification'),
            ('truncated',sample[:51],flags,b'','truncated ELF header'),
            ('kind',sample[:16]+b'\x01\0'+sample[18:],flags,b'','expected an executable or shared object'),
            ('abi',sample,['--print-os-abi','--set-os-abi','invalid'],b'System V\n','unrecognized OS ABI')]:
        report.append(run(name,data,opts,(1,printed,f'patchelf: {error}\n'.encode()),b'sentinel'))
    return report
