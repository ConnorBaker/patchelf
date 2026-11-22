"""Compare the two original-source predicates and the literal ordinary file edit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ['sdk','product','all_sections','surviving','original','driver']:
        p.add_argument(arg, type=Path)
    args = p.parse_args()
    def digest(data):
        return hashlib.sha256(data).hexdigest()
    def run(upper, *cmd):
        env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str,[upper,args.product]))}
        for key in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','PATCHELF_DEBUG']:
            env.pop(key,None)
        return subprocess.run([args.sdk/'lean','--run',*map(str,cmd)],env=env,capture_output=True,text=True)
    original = args.original.read_bytes()
    assert digest(original).startswith('564e8721')
    with tempfile.TemporaryDirectory(prefix='prefix-overlap-') as directory:
        w = Path(directory)
        cli=w/'MainOnly.lean'; cli.write_text('import Patchelf.Main\n')
        row=struct.unpack_from('<Q',original,40)[0]+20*64
        records={}
        for name in ['repaired','surviving-cross']:
            data=bytearray(original)
            if name=='repaired':
                struct.pack_into('<QQ',data,row+24,0x848,1)
            else:
                assert data[row+32]==18
                data[row+32]=21
            src=w/name;dst=w/(name+'.out')
            src.write_bytes(data);dst.write_bytes(b'SENT')
            operand='$ORIGIN/../lib'
            public=run(args.surviving,cli,'--add-rpath',operand,'--output',dst,src)
            old='original section or directory overlap'
            new='surviving original section or directory overlap'
            controls={}
            for label,upper,expected in [('all',args.all_sections,old),('surviving',args.surviving,None if name=='repaired' else new)]:
                checked=run(upper,args.driver,src,operand,'refusal' if expected else 'first',expected or dst)
                assert checked.returncode==0 and not checked.stderr,(label,checked)
                controls[label]=checked.stdout.strip()
            expected_rc=0 if name=='repaired' else 1
            known_out='b09ceb9d274f528b6d3f26d9aa18f5e81aae2f0f96fcde07e7e3d22af491121a' if name=='repaired' else digest(b'SENT')
            assert public.returncode==expected_rc and digest(dst.read_bytes())==known_out,(name,public)
            records[name]=dict(input=digest(data),output=known_out,rc=public.returncode,stdout=public.stdout,stderr=public.stderr,constructor=controls)
        print(json.dumps(records,indent=2))
if __name__=='__main__':
    main()
