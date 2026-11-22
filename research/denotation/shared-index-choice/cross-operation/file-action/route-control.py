"""Re-open the same defined local object by its table and symbol ordinal."""
import gzip
import hashlib
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parent = here.parent
fixture = parent.parents[2] / 'dynamic-path-window/insertion/placement/comparison/packaging-runpath-sequence/role-operands/fixtures/caller.gz'
case = runpy.run_path(str(parent / 'cases.py'))
src = case['image'](gzip.decompress(fixture.read_bytes()), 'watch')
assert len(src) == 70912

def objects(image):
    shoff, = struct.unpack_from('<Q', image, 40)
    count, = struct.unpack_from('<H', image, 60)
    sections = [struct.unpack_from('<IIQQQQIIQQ', image, shoff+i*64) for i in range(count)]
    assert max(s[4]+s[5] for s in sections if s[1] not in (0,8)) == len(image)
    found = {}
    for table, tab in enumerate(sections):
        if tab[1] not in (2,11):
            continue
        for symbol in range(tab[5]//tab[9]):
            row = tab[4] + tab[9]*symbol
            _, info, _, owner, va, size = struct.unpack_from('<IBBHQQ', image, row)
            if info%16 != 1 or not size or not 0 < owner < 0xff00:
                continue
            s = sections[owner]
            if s[1]==8 or not s[2]&2:
                continue
            assert s[3] <= va and va+size <= s[3]+s[5]
            pos = s[4] + va-s[3]
            found[table,symbol] = row, pos, image[pos:pos+size]
    return found

def check():
    old = objects(src)
    assert len(old) == 5
    sym, pos, value = old[25,50]
    assert sym+8 == 66808 and pos == 64976 and value == bytes([200])
    with tempfile.TemporaryDirectory(prefix='patchelf-declared-object-') as scratch:
        for delta, want in [(0,200), (1,1), (208,200)]:
            out = bytearray(src)
            struct.pack_into('<Q', out, case['NEEDED_WORD'], 456)
            struct.pack_into('<Q', out, sym+8, 130512+delta)
            assert all(out[p:p+len(v)]==v for _,p,v in old.values())
            _, p, v = objects(out)[25,50]
            assert p == pos+delta and v == bytes([want])
            print(delta, p, v.hex(), hashlib.sha256(out).hexdigest())
            file = Path(scratch) / f'case-{delta}'
            file.write_bytes(out)
            if editor := os.environ.get('PATCHELF_EDITOR'):
                assert hashlib.sha256(Path(editor).read_bytes()).hexdigest() == 'fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8'
                subprocess.run([editor,'validate',file], capture_output=True,check=True)
            if len(sys.argv)>1:
                report = subprocess.check_output([sys.argv[1], '--run', parent/'Objects.lean', file],
                                                 text=True, env=os.environ)
                assert f'25/50 section=20 va={130512+delta} origin={p} byte=some {want}' in report,report

if __name__=='__main__':
    check()
