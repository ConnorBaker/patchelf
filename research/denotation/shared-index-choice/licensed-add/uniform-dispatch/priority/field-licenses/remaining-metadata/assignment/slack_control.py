"""A separately observable retained byte sequence in the ignored DYNAMIC tail."""
import os
import runpy
import struct
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
cases = runpy.run_path(str(here/'cases.py'))
base = cases['BASE']

def observe(lean, lib, source, provider, work):
    env = dict(os.environ, LEAN_PATH=str(lib))
    (work/'libpkgdep.so').write_bytes(provider.read_bytes())
    command = work/'Main.lean'
    command.write_text('import Patchelf.Main\n')
    data = base['move'](source.read_bytes(),208)
    def dynamic(b):
        return base['g']['FIX']['sections'](b)['.dynamic'][2]
    pos = dynamic(data)[4] + 216
    data[pos:pos+8] = b'ELFslack'
    original, first, repeat, zero = [work/name for name in ('original', 'first', 'repeat', 'zero')]
    original.write_bytes(data)
    for src, dest, component in [(original,first,'x'),(first,repeat,'y')]:
        subprocess.run([lean,'--run',command,'--add-rpath',component,'--output',dest,src],env=env,check=True)
    b=bytearray(first.read_bytes())
    pos=dynamic(b)[4]+216
    assert b[pos:pos+8] == b'ELFslack'
    b[pos:pos+8]=bytes(8)
    zero.write_bytes(b)
    def read(path):
        return subprocess.check_output([sys.executable,'-IS',here/'slack.py',path],text=True).strip()
    vals=[read(p) for p in (original,first,repeat,zero)]
    assert vals==[b'ELFslack'.hex()]*3+['00'*8],vals
    check=subprocess.check_output([lean,'--run',here/'Check.lean',original,zero,'x'],env=env,text=True).strip()
    assert check=='(Except.ok (), true, #[true])'
    return dict(live=vals, zero_sha256=cases['sha'](b), zero_check=check)
