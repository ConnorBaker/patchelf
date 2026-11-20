"""Hold the runtime owner and its typed section fixed, changing the section-name selectors."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from intervene import layout


def source(seed, typed_decoy):
    data = bytearray(seed)
    position, _, sections = layout(seed, 23)
    real = sections[b'.rela.plt']
    alternate = sections[b'.alternate']
    struct.pack_into('<Q', data, position, real[3])
    table, = struct.unpack_from('<Q', data, 40)
    size, count = struct.unpack_from('<HH', data, 58)
    for i in range(count):
        pos = table + i * size
        name, = struct.unpack_from('<I', data, pos)
        if name == real[0]:
            struct.pack_into('<I', data, pos, alternate[0])
        if name == alternate[0]:
            struct.pack_into('<I', data, pos, real[0])
            if typed_decoy:
                struct.pack_into('<IIQQQQIIQQ', data, pos,
                                 real[0], real[1], real[2], alternate[3], alternate[4], *real[5:])
    return bytes(data)


def observe(file, libraries):
    data = file.read_bytes()
    pos, _, sections = layout(data, 23)
    address, = struct.unpack_from('<Q', data, pos)
    owners = [(name.decode(), row[1]) for name, row in sections.items() if row[3] == address]
    results = []
    for eager in (False, True):
        env = {'LD_LIBRARY_PATH': os.fspath(libraries)}
        if eager:
            env['LD_BIND_NOW'] = '1'
        results.append(subprocess.run([file], env=env, capture_output=True).returncode)
    return dict(digest=hashlib.sha256(data).hexdigest(), address=address, sections=owners, native=results)


def run(tool):
    here = Path(__file__).resolve().parent
    rows = {}
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        (stage / 'libboth.so').write_bytes(gzip.decompress((here / 'libboth.so.gz').read_bytes()))
        for typed in (False, True):
            before, middle, end = [stage / s for s in ('source', 'middle', 'end')]
            before.write_bytes(source(gzip.decompress((here / 'source.gz').read_bytes()), typed))
            before.chmod(0o755)
            original = observe(before, stage)
            assert original['sections'] == [('.alternate', 4)] and original['native'] == [11, 11]
            subprocess.run([tool, '--set-rpath', '$ORIGIN/lib', '--output', middle, before], check=True)
            subprocess.run([tool, '--remove-rpath', '--output', end, middle], check=True)
            assert original == observe(before, stage)
            rows['typed' if typed else 'names'] = [original, observe(middle, stage), observe(end, stage)]
    return dict(tool=hashlib.sha256(tool.read_bytes()).hexdigest(), cases=rows)


if __name__ == '__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('tool', type=Path)
    print(json.dumps(run(args.parse_args().tool.resolve()), indent=2))
