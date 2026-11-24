"""Use the same source DSO for original offsets, freshly elected names and the three-option command."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import runpy
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
sys.dont_write_bytecode=True

def run(tool,*args):
    return subprocess.run([tool,*args],capture_output=True)

def combined(cpp,candidate,d):
    a=runpy.run_path(str(HERE.parent.parent/'replay.py'))
    source=d/'start.so'; offsets=a['build'](source)
    original=source.read_bytes(); dynamic=next(s for s in a['sections'](original)[2] if s[1]==6)
    rows=range(dynamic[4],dynamic[4]+dynamic[5],16)
    operand=next(i+8 for i in rows if struct.unpack_from('<Q',original,i)[0] in (15,29))
    path,=struct.unpack_from('<Q',original,operand)
    active=next(i for i in rows if struct.unpack_from('<Q',original,i)[0]==14)
    stop=next(i for i in rows if struct.unpack_from('<Q',original,i)[0]==0)
    assert stop+32<=dynamic[4]+dynamic[5]
    for label,at,tag in [('active',active,14),('dormant',stop+16,1)]:
        raw=bytearray(original);struct.pack_into('<QQ',raw,at,tag,path+1)
        source.write_bytes(raw)
        for name,tool in [('upstream',cpp),('candidate',candidate)]:
            args=['--no-clobber-old-sections','--set-os-abi','Linux','--set-interpreter','/new/ld','--set-rpath',a['LONG']]
            queries=['--print-interpreter','--print-os-abi','--print-rpath']
            files=[]
            for printed in (False,True):
                out=d/'out.so'
                cmd=run(tool,*args,*(queries if printed else []),'--output',out,source)
                assert (cmd.returncode,cmd.stdout)==(0,b'/old/ld\nSystem V\n/old/search\n' if printed else b''),cmd
                assert run(tool,*queries,out).stdout==b'/new/ld\nLinux\n'+os.fsencode(a['LONG'])+b'\n'
                pieces,status=a['guest'](out,offsets)
                assert status==1 and pieces==(a['SONAME'],a['PATH'],a['INTERP'])
                files.append(out.read_bytes())
            assert files[0]==files[1] and source.read_bytes()==raw
            print(label,name,'joint ABI, interpreter and growing path; three fresh names; three old offsets; called',status)
if __name__=='__main__':
    cpp,selected,candidate=map(lambda x:Path(x).resolve(),sys.argv[1:])
    with TemporaryDirectory(prefix='patchelf-qualified-shared-') as tmp:
        d=Path(tmp)
        runpy.run_path(str(HERE.parent/'controls.py'))['check'](ROOT,cpp,selected,candidate,d,shared=True)
        combined(cpp,candidate,d)
