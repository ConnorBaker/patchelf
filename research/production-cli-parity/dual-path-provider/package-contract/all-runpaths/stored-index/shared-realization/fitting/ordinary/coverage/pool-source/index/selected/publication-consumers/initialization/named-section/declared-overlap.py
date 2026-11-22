"""Compare the emitted-file validity and package observers on one declared section."""
import argparse
import gzip
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE.parent / 'replay.py'))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('native', type=Path)
parser.add_argument('lean', type=Path)
parser.add_argument('lean_path', help='the authenticated 599b3eb9 project and Cli import paths')
args = parser.parse_args()
assert fixture['sha'](args.native) == '671540d7e91606f62a24098aa30b87bc8998a64d108d6c86b23e89d2d594d3e3'

with tempfile.TemporaryDirectory(prefix='patchelf-declared-overlap-') as tmp:
    work = Path(tmp)
    src, out, changed = (work / (name + '.so') for name in ('source', 'ordinary', 'overlap'))
    packed = subprocess.check_output(['git', 'show', '411ec78a6:lean/tests/fixtures/init-source.so.gz'], cwd=HERE)
    src.write_bytes(gzip.decompress(packed))
    assert fixture['sha'](src) == '3bdcfbc862a540e9d7befebd6f723970c9ea5a4c55a85a66e0e380401f024bce'
    subprocess.run([args.native.resolve(), '--force-rpath', '--set-rpath', fixture['REQUEST'],
                    '--output', out, src], check=True)
    assert fixture['sha'](out) == '292898b871f47fe68ec41d93b58245aed504653f0b89bd99be5855f02876c945'
    data = bytearray(out.read_bytes())
    table, = struct.unpack_from('<Q', data, 40)
    width, count, names = struct.unpack_from('<HHH', data, 58)
    strings, = struct.unpack_from('<Q', data, table + names * width + 24)
    fields = {}
    for i in range(count):
        row = table + i * width
        index, = struct.unpack_from('<I', data, row)
        name = data[strings + index:data.index(0, strings + index)].decode()
        fields[name] = row + 24
    pos = fields['.comment']
    assert struct.unpack_from('<QQ', data, pos) == (65536, 45)
    text, = struct.unpack_from('<Q', data, fields['.text'])
    assert text == 824
    struct.pack_into('<Q', data, pos, text)
    changed.write_bytes(data)
    assert fixture['sha'](changed) == '8f2821aa575cc01082433b1dc3745a08f0bfd559c384e8e2ff2e3dff52efd2fc'
    results = fixture['check_readers'](args.lean.resolve(), args.lean_path, src, out, [out, changed])
    ordinary, overlap = results['ordinary'], results['overlap']
    assert ordinary['validate'] == 'true' and overlap['validate'] == 'false'
    for label in ('check', 'occurrences', 'objects', 'versions', 'relocations', 'flagBytes', 'pathBytes'):
        assert ordinary[label] == overlap[label] == 'ok'
    for label in ('policies', 'flagBytesReturnedSupplied', 'pathBytesReturnedSupplied'):
        assert ordinary[label] == overlap[label] == 'true'
    assert fixture['observe'](out) == fixture['observe'](changed) == [112, 212]
    print('Both files return 112,212 and pass the public path checks. Only the ordinary output validates.')
