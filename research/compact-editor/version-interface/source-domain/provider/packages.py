"""Exercise the provider command recorded inside unmodified auditwheel and the same edit with a live path."""
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from subscriber import owner

HERE = Path(__file__).resolve().parent
WHEEL = runpy.run_path(str(HERE.parent / 'wheels.py'))
OLD = WHEEL['OLD']

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, **kw):
    result = subprocess.run(argv, text=True, capture_output=True, **kw)
    if result.returncode:
        raise RuntimeError(f'{argv}\n{result.stdout}\n{result.stderr}')
    return result


def check(editor, proofs, root):
    assert importlib.metadata.version('auditwheel') == '6.8.2'
    wheel, donor = WHEEL['make'](root, False, True)
    src = donor / OLD
    assert sha(src) == 'b9b03f23fbde286118cb28b02ce3a1d72b11171a71fd75d0ea6d5c5358b65da8'
    name = 'librelocanswer-' + sha(src)[:8] + '.so.1'
    args = ['--set-soname', name, '--remove-rpath']
    tools = root / 'tools'
    tools.mkdir()
    shim = tools / 'patchelf'
    shim.write_text('#!/bin/sh\nif [ "$1" = --set-soname ]; then\n'
                    '  for file do :; done\n  cp "$file" "$DONOR"\n  printf "%s\\n" "$@" > "$ARGV"\nfi\n'
                    'exec "$EDITOR" "$@"\n')
    shim.chmod(0o755)
    env = os.environ | dict(PATH=str(tools) + ':' + os.defpath, DONOR=str(root/'captured'),
                            ARGV=str(root/'args'), EDITOR=str(editor))
    run([sys.executable,'-m','auditwheel','repair','--plat','manylinux_2_39_'+platform.machine(),
         '-w',root/'dist',wheel], env=env)
    assert (root/'captured').read_bytes() == src.read_bytes()
    captured = (root/'args').read_text().splitlines()
    assert captured[:-1] == args and Path(captured[-1]).name == name
    moved = root / 'moved'
    with ZipFile(next((root/'dist').glob('*.whl'))) as package:
        package.extractall(moved)
    installed = moved/'relocprobe.libs'/name

    samples = [('actual',src),('with-runpath',root/'path.so'),('subscriber',owner(root,'watch.so'))]
    run([editor,'--set-rpath','$ORIGIN/private','--output',samples[1][1],src])
    def consumer(path, watch):
        code = ('import ctypes as c,sys; a=c.CDLL(sys.argv[1]); r=c.CDLL(None).dlvsym; '
                'r.argtypes=[c.c_void_p,c.c_char_p,c.c_char_p];r.restype=c.c_void_p;'
                'print(c.CFUNCTYPE(c.c_int)(r(a._handle,b"relocanswer",b"RELOC_1"))()'
                + (',c.c_ubyte.in_dll(a,"watch").value' if watch else '') + ')')
        return run([sys.executable,'-c',code,path]).stdout.strip()
    observations = {}
    for label, original in samples:
        mid, output = root/(label+'.mid'), root/(label+'.out')
        run([editor,*args[:2],'--output',mid,original])
        env = dict(os.environ, SOURCE=str(original), INTERMEDIATE=str(mid), NAME=name)
        assert consumer(mid,label=='subscriber') == consumer(original,label=='subscriber')
        expected = '73 29' if label=='subscriber' else '73'
        assert consumer(original,label=='subscriber') == expected
        before = original.read_bytes()
        outcomes = []
        for print_name in [False, True]:
            shutil.copyfile(original,output)
            result = subprocess.run([editor,*(['--print-soname'] if print_name else []),*args,output],
                                    text=True,capture_output=True,check=False)
            assert result.stdout == (OLD+'\n' if print_name else '')
            assert (result.returncode != 0) == (label=='subscriber')
            if label=='subscriber':
                assert result.stderr.strip() == 'patchelf: changed initialized DYNAMIC object'
                assert output.read_bytes() == before
                seeded = root/'destination'; seeded.write_bytes(b'unchanged')
                failed = subprocess.run([editor,*args,'--output',seeded,original],capture_output=True)
                assert failed.returncode == 1 and seeded.read_bytes()==b'unchanged'
            else:
                assert consumer(output,False) == '73' and run([editor,'--print-rpath',output]).stdout == '\n'
                assert run([editor,'--print-soname',output]).stdout == name+'\n'
                assert run(['readelf','-VW',original]).stdout.split('Version definition section')[1].split('Addr: ')[1].splitlines()[1:] == \
                       run(['readelf','-VW',output]).stdout.split('Version definition section')[1].split('Addr: ')[1].splitlines()[1:]
                env['EXPECTED']=str(output)
            outcomes.append(sha(output))
        assert outcomes[0] == outcomes[1]
        if label=='actual':
            assert output.read_bytes() == installed.read_bytes() == mid.read_bytes()
        if label=='with-runpath':
            assert output.read_bytes() != mid.read_bytes() and run([editor,'--print-rpath',mid]).stdout=='$ORIGIN/private\n'
        result=run(['lake','env','lean','-DwarningAsError=true',HERE/'Check.lean'],cwd=proofs,env=env)
        observations[label]=[sha(original),sha(mid),sha(output),expected,result.stdout.strip()]
    donor.rename(root/'withdrawn')
    assert WHEEL['BASE']['load'](moved).stdout=='73\n'
    installed.rename(root/'withdrawn-graft.so')
    lost = WHEEL['BASE']['load'](moved)
    assert lost.returncode and name in lost.stderr
    return dict(native=sha(editor),provider_argv=captured[:-1],cases=observations,
                relocated=73,graft_withdrawn=lost.returncode)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='wheel-provider-proof-') as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(work)),indent=2))
