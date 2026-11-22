"""Run on the c692 Interior comparison's existing product prefix; no product build."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
TEXT = '$ORIGIN/../lib/long-directory-name'
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sdk', type=Path, required=True, help='Lean 4.29.1 bin')
    ap.add_argument('--lib', type=Path, required=True, help='frozen Interior product library')
    args = ap.parse_args()
    sdk = args.sdk.resolve()
    product = str(args.lib.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ['PATH'], LEAN_PATH=product)
        def run(cmd, **kwargs):
            return sp.run(cmd,cwd=work,env=env,check=True,**kwargs)
        with tarfile.open(HERE.parent.parent/'fixtures.tar.gz') as archive:
            base = archive.extractfile('base').read()
        assert hashlib.sha256(base).hexdigest()=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        for pos, expected, source_sha in [(0x210,[7],'f71b36ae5f6eac03e40886d9e6ca1121c9f7e1f8eda310e6b4380253ec1bba25'),
                                        (0x1d2,[0,1,2,4,5,6,7,8],'72c7c88681fa3f8e23d1a9db50d6daf91597cd8b6b96d14c5395cf0161b8a889')]:
            src=work/f'source-{pos}'
            b=bytearray(base)
            b[0xf0+24+4]=17
            struct.pack_into('<HQQ',b,0xf0+24+6,8,0x400000+pos,1)
            src.write_bytes(b)
            assert digest(src)==source_sha
            out=work/f'out-{pos}'
            observed=run([sdk/'lean','--run',HERE.parent/'Interior.lean',src,TEXT,out],capture_output=True,text=True).stdout
            assert observed.splitlines()==[f'cut {k} accepted 67113 bytes' if k in expected else
                f'cut {k} refused initial object data changed' for k in range(9)]
            print(observed,end='')
            for file in [src,*[work/f'out-{pos}.{k}' for k in expected]]:
                file.chmod(0o755)
                assert sp.run([file]).returncode==53
                code='import ctypes,sys;lib=ctypes.CDLL(sys.argv[1]);print(*(ctypes.c_ubyte.in_dll(lib,n).value for n in ("_start","sampled")))'
                values=sp.check_output([sys.executable,'-IS','-c',code,file],text=True).strip()
                assert values==('44 0' if pos==0x210 else '64 0')
                print(file.name,digest(file),53,values)
        env['LEAN_PATH']=str(work)
        (work/'CutRead.lean').write_bytes((HERE/'CutRead.lean').read_bytes())
        run([sdk/'lean','-DwarningAsError=true','-o','CutRead.olean','CutRead.lean'])
        run([sdk/'leanchecker','CutRead'])
        run([sdk/'lean','-DwarningAsError=true','--run',HERE/'Checks.lean',work/'source-528',work/'out-528.7'])

if __name__=='__main__':
    main()
