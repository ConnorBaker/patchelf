"""Check the boundary of the selected-occurrence domain on the existing high ELF64 source."""
import hashlib
import runpy
import struct
import subprocess as sp
import sys
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
b=runpy.run_path(str(here.parent/'roster-boundary.py'))
ctl=b['CTL']
def main(lean):
    repo=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='patchelf-high-subscriber-') as tmp:
        d=Path(tmp);tool=d/'editor'
        archive=Path.home()/'.cache/patchelf-research/verified-native'/ctl['SHA']/'patchelf.zst'
        sp.run(['zstd','-dq',archive,'-o',tool],check=True);tool.chmod(0o700)
        assert ctl['digest'](tool)==ctl['SHA']
        b['fixtures'](repo,d)
        cache=d/'cached';sp.run([tool,'--build-resolution-cache','--output',cache,d/'watch'],check=True)
        source=d/'high';source.write_bytes(b['high_owner'](cache))
        assert ctl['digest'](source)=='2c9f0820b9d0189dfdd5a943c185bc038b48115a2b17195e9e06dd6a330b3b09'
        sp.run([tool,'validate',source],capture_output=True,check=True);b['loader'](source)
        for ids,code,reason in [
            ([],224,None),([50],456,None),([50,50],456,None),
            ([47],None,'object extends beyond its declared section'),
            ([50,47],None,'object extends beyond its declared section'),
            ([999],None,'missing enrolled symbol occurrence')]:
            out=d/'out';out.write_bytes(b'unchanged');before=out.stat()
            prior=source.read_bytes()
            r=sp.run([lean,'--run',here.parents[1]/'FileRun.lean',
                    *(f'25:{n}' for n in ids),'--',*ctl['REPLACE'],'--output',out,source],capture_output=True,text=True)
            assert not r.stdout and source.read_bytes()==prior
            if reason:
                assert r.returncode==1 and r.stderr.strip()=='patchelf: '+reason
                assert out.read_bytes()==b'unchanged' and (out.stat().st_mode,out.stat().st_mtime_ns)==(before.st_mode,before.st_mtime_ns)
            else:
                data=out.read_bytes()
                assert r.returncode==0 and not r.stderr and b['read50'](data)==(code%256)
                assert struct.unpack_from('<Q',data,0xfdc8+8)[0]==code
                sp.run([tool,'validate',out],capture_output=True,check=True);b['loader'](out)
            print(ids,r.returncode,ctl['digest'](out),r.stderr.strip())
if __name__=='__main__':main(sys.argv[1])
