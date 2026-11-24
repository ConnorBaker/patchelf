"""Reopen query, private/fitting SET and partial multi-file publication from a moved package."""
from pathlib import Path
import os
import shutil
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent/'package-review'))
from check import ENV, FLAG, OLD, NEW, STAMP, fixture, run

def cases(work,candidate,upstream):
    folder=work/'package';folder.mkdir();fixture(folder)
    original={n:(folder/n).read_bytes() for n in ('absent','resident')}
    def reset():
        for n,b in original.items():
            f=folder/n;f.write_bytes(b);f.chmod(0o751);os.utime(f,ns=(STAMP,STAMP))
    def provider(key):
        return run([folder/'probe',folder/key],Path('/'),check=True).stdout.strip().decode()
    for label,tool in [('candidate',candidate),('upstream',upstream)]:
        reset()
        assert run([tool,FLAG,'--print-rpath','resident','absent'],folder,check=True).stdout==OLD.encode()+b'\n\n'
        assert all((folder/n).stat().st_mtime_ns==STAMP for n in original)
        assert run([tool,FLAG,'--set-rpath',OLD,'resident'],folder,check=True).stdout==b''
        assert (folder/'resident').stat().st_mtime_ns==STAMP and (folder/'resident').read_bytes()==original['resident']
        dest=folder/'out';dest.write_bytes(b'original');dest.chmod(0o640)
        for request in (NEW,NEW+':'+('p'*1024)):
            p=run([tool,'--print-rpath','--set-rpath',request,FLAG,'--output',dest,'resident'],folder,check=True)
            assert p.stdout==OLD.encode()+b'\n' and dest.stat().st_mode&0o777==0o640 and provider('out')=='29'
            assert run([tool,'--print-rpath',dest],folder,check=True).stdout==request.encode()+b'\n'
        for order in [('absent','resident'),('resident','absent')]:
            reset();p=run([tool,FLAG,'--print-rpath','--set-rpath',NEW,*order],folder,check=True)
            assert p.stdout==b''.join((OLD.encode() if n=='resident' else b'')+b'\n' for n in order)
            folder=folder.rename(work/'relocated')
            assert [provider(n) for n in order]==['29','29']
            print(label,order,'published',p.stdout.splitlines(),[provider(n) for n in order])
            folder=folder.rename(work/'package')
        reset();(folder/'broken').write_bytes(b'invalid ELF')
        for order in [('resident','broken'),('broken','resident')]:
            reset();p=run([tool,FLAG,'--print-rpath','--set-rpath',NEW,*order],folder)
            assert p.returncode and p.stdout==(OLD.encode()+b'\n' if order[0]=='resident' else b'')
            assert provider('resident')==('29' if order[0]=='resident' else '17')
            assert (folder/'broken').read_bytes()==b'invalid ELF'
            print(label,order,'refused',p.stdout.splitlines(),provider('resident'))
    reset()
    dest=folder/'out';dest.write_bytes(b'original')
    p=run([candidate,FLAG,'--add-needed','libunrelated.so','--output',dest,'absent'],folder)
    assert p.returncode and not p.stdout and dest.read_bytes()==b'original'
    print('The unsupported flag combination preserved its 0640 destination.')
if __name__=='__main__':
    tools=[Path(a).resolve() for a in sys.argv[1:]]
    with TemporaryDirectory(prefix='patchelf-kept-file-action-') as d:cases(Path(d),*tools)
