"""Rebuild the views on the source release and exercise its normal CLI and stored reader law."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
BINDINGS = json.loads((HERE/'results.json').read_text())

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def archive(revision, directory, work):
    with TemporaryFile() as tar:
        run('git','archive',revision,directory,cwd=REPO,stdout=tar)
        tar.seek(0)
        run('tar','xf','-',cwd=work,stdin=tar)

def verify(path, name):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == BINDINGS['sha256'][name], name

def main():
    make = runpy.run_path(str(HERE/'candidate.py'))['make']
    with TemporaryDirectory(prefix='patchelf-stopped-view-') as tmp:
        work = Path(tmp)
        archive(BINDINGS['selected'],'editor',work)
        archive(BINDINGS['upstream'],'src',work)
        editor = work/'editor'
        assert BINDINGS['sdk'] in subprocess.check_output(['lean','--version'],cwd=editor,text=True)
        run('g++','-std=c++17','-O1','src/patchelf.cc','-o','upstream',cwd=work)
        verify(work/'upstream','upstream')
        source = editor/'Editor/Dynamic.lean'
        original = source.read_text()
        proofs = work/'proof'; proofs.mkdir()
        for tool in ['ordinal','copy','slice','put']:
            if tool != 'ordinal':
                source.write_text(make(original,tool))
            run('lake','build','patchelf',*(['+Editor.DynamicWire'] if tool=='ordinal' else []),cwd=editor)
            native = work/tool
            shutil.copy2(editor/'.lake/build/bin/patchelf',native)
            verify(native,tool)
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[proofs,editor/'.lake/build/lib/lean'])))
            if tool == 'ordinal':
                for name in ['View','Fast']:
                    shutil.copyfile(HERE/(name+'.lean'),proofs/(name+'.lean'))
                    run('lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean',cwd=proofs,env=env)
                run('leanchecker','--fresh','Fast',cwd=proofs,env=env)
            if tool in ['ordinal','put']:
                lib = work/'witness.so'
                run('gcc','-x','c','-','-fPIC','-shared','-Wl,--spare-dynamic-tags=4096','-o',lib,
                    input='int answer(void){return 37;}',text=True)
                def run_witness():
                    return subprocess.check_output(['lean','--run',str(HERE/'Witness.lean'),str(lib)],
                                                   cwd=proofs,env=env,text=True).splitlines()
                name = 'old' if tool == 'ordinal' else 'put'
                observed = run_witness()
                assert observed == BINDINGS['zero_terminal'][name], observed
                data = bytearray(lib.read_bytes())
                hdr, = struct.unpack_from('<Q',data,32)
                stride,count = struct.unpack_from('<HH',data,54)
                ((pos,size),) = [(p[2],p[5]) for i in range(count)
                                 if (p:=struct.unpack_from('<IIQQQQQQ',data,hdr+i*stride))[0]==2]
                stop = next(i for i in range(size//16) if not struct.unpack_from('<Q',data,pos+i*16)[0])
                struct.pack_into('<Q',data,pos+16*stop+8,133)
                lib.write_bytes(data)
                observed = run_witness()
                assert observed == BINDINGS['witness'][name], observed
        run(sys.executable,HERE/'packages.py',cwd=work)
        output = subprocess.check_output([sys.executable,HERE/'listing.py'],cwd=work,text=True)
        assert output.splitlines()==BINDINGS['listing']
        print(output,end='')

if __name__ == '__main__':
    main()
