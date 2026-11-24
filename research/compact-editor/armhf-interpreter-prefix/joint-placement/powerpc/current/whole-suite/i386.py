"""Read the guest auxiliary vector after the same public requests on the same input."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


def check(d, original, tools):
    qemu, cc, ld = (os.environ[k] for k in ('QEMU_I386','CLANG','LD_LLD'))
    libs = Path(os.environ['I386_SYSROOT'])/'lib'
    root = d/'root'
    for k in ['lib','foo']:
        (root/k).mkdir(parents=True)
    shutil.copy2(libs/'ld-linux.so.2',root/'lib/ld-linux.so.2')
    (root/'lib/ld-linux-aarch64.so.1').symlink_to('ld-linux.so.2')
    shutil.copy2(libs/'libc.so.6',root/'foo/libc.so.6')
    subprocess.run([cc,'--target=i686-linux-gnu','-fPIC','-Os','-c',Path(__file__).with_name('count.c'),'-o',d/'count.o'],check=True)
    subprocess.run([ld,'-m','elf_i386','-shared',d/'count.o','-o',root/'lib/count-check.so'],check=True)
    interp = ['--set-interpreter','/lib/ld-linux-aarch64.so.1']
    path = ['--set-rpath','/'+'x'*3705]
    def observe(file):
        b=file.read_bytes()
        obs=dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
                 phnum=struct.unpack_from('<H',b,44)[0],phoff=struct.unpack_from('<I',b,28)[0])
        for name,extra in [('plain',[]),('observer',['-E','LD_PRELOAD=/lib/count-check.so'])]:
            g=subprocess.run([qemu,'-L',root,'-E','LD_LIBRARY_PATH=/foo',*extra,file],capture_output=True)
            obs[name]=[g.returncode,g.stdout.decode(),g.stderr.decode()]
        assert obs['plain']==[0,'Hello world\n','']
        assert obs['observer']==([10,'',''] if obs['phnum']==10 else obs['plain'])
        return obs
    data={'original':observe(original)}
    assert data['original']['sha256']=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
    for ix,tool in enumerate(tools):
        prefix=str(ix)
        mid=d/(prefix+'mid')
        for tag,src,flags in [('mid',original,interp),('compound',original,interp+path),
                              ('print-compound',original,['--print-interpreter']+interp+path),
                              ('selected-mid',d/'0mid',path),('own-mid',mid,path)]:
            out=d/(prefix+tag)
            got=subprocess.run([tool,'--page-size','4096',*flags,'--output',out,src],check=True,capture_output=True)
            assert got.stdout==(b'/lib/ld-linux.so.2\n' if tag=='print-compound' else b'')
            data[prefix+tag]=observe(out)
        assert data[prefix+'compound']==data[prefix+'print-compound']
    return data

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as t:
        print(json.dumps(check(Path(t),Path(sys.argv[1]).resolve(),[Path(a).resolve() for a in sys.argv[2:]]),indent=2))
