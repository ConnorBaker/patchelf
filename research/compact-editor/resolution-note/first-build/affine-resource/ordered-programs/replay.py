"""Run on the authenticated packed release with its declared SDK on PATH."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
ed = Path(sys.argv[1]).resolve()
repeat = here.parents[2] / 'repeat'
manifest = repeat / 'direct-packed-package.json'
release = json.loads(manifest.read_bytes())
measure = runpy.run_path(str(repeat/'direct_release.py'))['measurements']
bound = measure(ed, release['distribution'], manifest)
assert bound['editor_sha256'] == release['editor_sha256']
for k in ('product','product_interfaces','tools'):
    assert bound['bindings'][k] == release['bindings'][k]
assert subprocess.check_output(['lean','--version'],text=True).strip() == release['sdk']
normal=ed/'.lake/build'
native=normal/'bin/patchelf'
z=Path('/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1')
h=Path('/nix/store/hwrycgha80xa6n743pfqa3s1wn4bakx7-hello-2.12.3/bin/hello')

with tempfile.TemporaryDirectory(prefix='ordered-source-rows-') as tmp:
    w=Path(tmp)
    env=dict(os.environ,LC_ALL='C',LEAN_PATH=os.pathsep.join(map(str,(w,normal/'lib/lean',ed/'proofs/.lake/packages/batteries/.lake/build/lib/lean'))))
    def run(*args):
        return subprocess.run(args,cwd=w,env=env,check=True,stdout=subprocess.PIPE).stdout
    def show(*args):
        print(run(*args).decode(),end='',flush=True)
    for module in ('Affine','Tail','Prefix','End','Rows','Admission','Resource'):
        if module in ('Affine','Tail'):
            show(sys.executable, here/('generate.py' if module=='Affine' else 'tails.py'),ed)
        else:
            shutil.copyfile(here/(module+'.lean'),w/(module+'.lean'))
        show('lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean')
    show('leanchecker','--fresh','Resource')
    print('source and all-input bridge kernel passed',flush=True)
    vm=['lean','--load-dynlib='+str(normal/'lib/libelf__editor_Editor.so'),'--run']
    def cache(src,out,page=None):
        opts=['--page-size',page] if page else []
        run(native,*opts,'--build-resolution-cache','--output',out,src)
        show(*vm,here/'Case.lean',src,out,*([page] if page else []))
    cache(z,w/'z.out')
    cache(h,w/'hello')
    assert run(w/'hello')==run(h)==b'Hello, world!\n'
    local=Path('/usr/lib/aarch64-linux-gnu/libz.so.1')
    run(native,'--build-resolution-cache','--output','unresolved',local)
    assert local.read_bytes()==(w/'unresolved').read_bytes()
    path=b'$ORIGIN/'+b'lib/'*1024
    (w/'path').write_bytes(path)
    run(native,'--set-rpath',path.decode(),'--output','path.out',z)
    show(*vm,here/'Pool.lean',z,w/'path.out',w/'path')
    run('cc','-shared','-fPIC',here/'gap.c','-Wl,-Tdata=0x1000000,-rpath,/usr/lib/aarch64-linux-gnu','-o','gap.so')
    for file,page in [('gap.default',None),('gap.explicit','4096')]:
        cache(w/'gap.so',w/file,page)
    for file in ('gap.so','gap.default','gap.explicit'):
        assert ctypes.CDLL(str(w/file)).package_answer()==37
    def eh_frame(b):
        start=struct.unpack_from('<Q',b,32)[0]
        count=struct.unpack_from('<H',b,56)[0]
        matches=[start+k*56 for k in range(count) if struct.unpack_from('<I',b,start+k*56)[0]==0x6474e550]
        row,=matches
        return row
    b=bytearray(z.read_bytes())
    at=eh_frame(b)+24
    addr=struct.unpack_from('<Q',b,at)[0]
    struct.pack_into('<Q',b,at,addr+4096)
    (w/'physical.so').write_bytes(b)
    cache(w/'physical.so',w/'physical.out')
    run('cc','-O2','-o','live',here.parent/'live.c','-ldl')
    for file in ('physical.so','physical.out'):
        assert run(w/'live',w/file).splitlines()[-1]==b'1.3.2'
    out=(w/'physical.out').read_bytes()
    assert struct.unpack_from('<QQ',out,eh_frame(out)+16)==(addr,addr+4096)
    print('running package_answer 37; zlibVersion 1.3.2; EH_FRAME VA/PAddr',addr,addr+4096)
    for file in ('z.out','hello','path.out','gap.default','gap.explicit','physical.out'):
        print(file,hashlib.sha256((w/file).read_bytes()).hexdigest())
