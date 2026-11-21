"""Same ELF32 add-needed request on archived GNU/lld page-size controls.
Explicit qemu/ld-linux execution; this is not the host-exact upstream script.
"""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def observe(path):
    b = path.read_bytes()
    assert b[:6] == b'\x7fELF\1\1'
    phoff = struct.unpack_from('<I', b, 28)[0]
    stride, count = struct.unpack_from('<HH', b, 42)
    programs = [struct.unpack_from('<8I', b, phoff + stride*i) for i in range(count)]
    loads = [p for p in programs if p[0] == 1]
    dynamic, = [p for p in programs if p[0] == 2]

    def cell(va):
        owners = [p for p in loads if p[4] and p[2]//4096*4096 <= va < (p[2]+p[4]+4095)//4096*4096]
        p = owners[-1]
        offset = p[1]//4096*4096 + va - p[2]//4096*4096
        assert 0 <= offset < len(b)
        return offset, p[6]

    def mapped(va, size):
        return bytes(b[cell(a)[0]] for a in range(va, va+size))

    raw = mapped(dynamic[2], dynamic[4])
    assert raw == b[dynamic[1]:dynamic[1]+dynamic[4]]
    rows = []
    for at in range(0, len(raw)-7, 8):
        tag, value = struct.unpack_from('<II', raw, at)
        if tag == 0:
            break
        rows.append((tag, value))
    else:
        raise AssertionError('unterminated DYNAMIC')
    def value(tag):
        selected, = [v for t, v in rows if t == tag]
        return selected
    pool = mapped(value(5), value(10))
    def name(index):
        return pool[index:pool.index(0, index)].decode('ascii')
    index, = [i for i, (tag, _) in enumerate(rows) if tag == 21]
    debug_va = dynamic[2] + index*8
    debug_backing = [cell(a) for a in range(debug_va, debug_va+8)]
    return {'sha256': sha(path), 'size': len(b), 'elf_type': struct.unpack_from('<H', b, 16)[0],
            'loads': loads, 'dynamic': dynamic,
            'debug': {'ordinal': index, 'tag_va': debug_va, 'value_va': debug_va+4,
                      'value': rows[index][1], 'file_offsets_and_flags': debug_backing},
            'nominal_writable_cover': any(p[6]&2 and p[2] <= dynamic[2] and dynamic[2]+dynamic[5] <= p[2]+p[5] for p in loads),
            'mapped_dynamic_writable': all(cell(a)[1]&2 for a in range(dynamic[2], dynamic[2]+dynamic[4])),
            'needed': [name(v) for t, v in rows if t == 1]}


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--editor', action='append', required=True, help='LABEL=PATH; may repeat')
parser.add_argument('--qemu', type=Path, required=True)
parser.add_argument('--loader', type=Path, required=True)
parser.add_argument('--libdir', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
a = parser.parse_args()
editors = {label: Path(path).resolve() for label, path in (s.split('=', 1) for s in a.editor)}
packet = Path(__file__).resolve().parent
archive = (packet/'fixtures.tar.gz').read_bytes()
assert hashlib.sha256(archive).hexdigest() == '3c589be0b6330fcfe81d523d9bda0636eb16412acf93e61b30493820421bc21d'
manifest = json.loads((packet/'manifest.json').read_text())
report = {'execution': 'explicit qemu and guest loader; not host-exact upstream script',
          'editors': {n: sha(p) for n, p in editors.items()}, 'originals': {}, 'edits': {}}
with tempfile.TemporaryDirectory(prefix='patchelf-elf32-add-needed-') as temp:
    work = Path(temp)
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(archive))) as tar:
        assert set(tar.getnames()) == set(manifest)
        for member in tar:
            assert member.isfile() and not Path(member.name).is_absolute() and '..' not in Path(member.name).parts
            path = work/member.name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(tar.extractfile(member).read())
            path.chmod(0o755)
            assert sha(path) == manifest[member.name]['sha256']
    for linker in ['gnu', 'lld']:
        package = work/linker
        def guest(path, eager=False):
            env = {'PATH': os.defpath, 'LC_ALL': 'C'}
            if eager:
                env['LD_BIND_NOW'] = '1'
            r = subprocess.run([a.qemu.resolve(), a.loader.resolve(), '--inhibit-cache', '--library-path',
                                str(package)+':'+str(a.libdir.resolve()), path], env=env, capture_output=True, timeout=15)
            return {'exit': r.returncode, 'stdout': r.stdout.decode(errors='replace'),
                    'stderr': r.stderr.decode(errors='replace').replace(str(work), '$WORK')}
        for page in ['ordinary', 'large']:
            original = package/page
            key = linker+'/'+page
            before = observe(original)
            report['originals'][key] = {'observation': before, 'lazy': guest(original), 'eager': guest(original, True)}
            assert report['originals'][key]['lazy']['exit'] == report['originals'][key]['eager']['exit'] == 0
            for label, editor in editors.items():
                output = package/(page+'-'+label)
                shutil.copyfile(original, output)
                output.chmod(0o755)
                r = subprocess.run([editor, '--add-needed', 'libfoo.so', output], capture_output=True, timeout=30)
                if linker == 'gnu':
                    assert r.returncode == 0, r.stderr
                result = {'edit_exit': r.returncode, 'edit_stderr': r.stderr.decode(errors='replace')}
                if r.returncode:
                    result['unchanged_on_refusal'] = output.read_bytes() == original.read_bytes()
                    assert result['unchanged_on_refusal']
                else:
                    after = observe(output)
                    assert after['elf_type'] == before['elf_type'] == 2
                    assert after['needed'].count('libfoo.so') == 1
                    assert [s for s in after['needed'] if s != 'libfoo.so'] == before['needed']
                    assert after['mapped_dynamic_writable'] and after['nominal_writable_cover']
                    result.update(observation=after, lazy=guest(output), eager=guest(output, True))
                    assert result['lazy']['exit'] == result['eager']['exit'] == 0
                    for name in ['libfoo.so', 'libbar.so']:
                        dep = package/name
                        absent = package/(name+'.absent')
                        dep.rename(absent)
                        try:
                            result['without_'+name] = guest(output)
                            assert result['without_'+name]['exit'] == 127
                        finally:
                            absent.rename(dep)
                report['edits'][key+'/'+label] = result
            assert sha(original) == before['sha256']
a.output.write_text(json.dumps(report, indent=2)+'\n')
print('PASS: originals, edits, DYNAMIC/DT_DEBUG backing, lazy/eager and dependency withdrawals; refusals reported explicitly')
