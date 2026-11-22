"""Challenge the source role proof against every suffix in the actual private linked table."""
from pathlib import Path
import argparse
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORIGINAL = runpy.run_path(str(HERE.parents[1] / 'missing-spelling.py'))
REPO = next(p for p in HERE.parents if p.name == 'research').parent

def grid(lean):
    with TemporaryDirectory(prefix='patchelf-spelling-role-indices-') as tmp:
        root = Path(tmp)
        ORIGINAL['fixtures'](REPO,root)
        strict = (root/'strict').read_bytes()
        assert ORIGINAL['digest'](strict) == 'cafaa73a5d3e47bf517cd02c33cf955c2646dd782b135c8371af8b3283a4cc06'
        _,sections,names = ORIGINAL['CACHE']['sections'](strict)
        linked = sections[sections[names.index(b'.dynamic')][6]]
        cases = []
        for i in range(456,471):
            cases.append((i,b'',i >= 469))
        cases.extend([(467,b':x',True),(467,b':y',False)])
        files = []
        for i,suffix,ok in cases:
            data = bytearray(strict)
            struct.pack_into('<Q',data,ORIGINAL['PATH_WORD'],i)
            start = linked[4]+i
            data[start:start+len(suffix)] = suffix
            f = root / f'{"retains" if ok else "loses"}-{i}-{suffix.hex()}'
            f.write_bytes(data)
            files.append(f)
        subprocess.run([lean,'-DwarningAsError=true','--run',HERE/'RoleCases.lean',root/'strict',*files],check=True)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean',type=Path)
    grid(parser.parse_args().lean)
