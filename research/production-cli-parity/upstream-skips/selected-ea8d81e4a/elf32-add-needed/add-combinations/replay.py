"""Repeat the ordinary ADD matrix with existing native editors and optional Main tier."""
import argparse
import ast
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tarfile
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', type=Path, required=True)
p.add_argument('--editor', action='append', default=[], help='LABEL=PATH; execute in this order')
p.add_argument('--prefix', type=Path, help='Optional exact 508 Main tier; verified by adjacent normal42.gz')
p.add_argument('--lean', type=Path)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
base = 'research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/'
def git(name):
    return subprocess.check_output(['git', '-C', str(a.repo), 'show', '3cdde85c:' + base + name])
# Reuse the immutable independent mapped reader, not a second runtime decoder.
module = ast.parse(git('replay.py'))
module.body = [n for n in module.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.FunctionDef))]
namespace = {}
exec(compile(module, 'pinned-observer', 'exec'), namespace)
def observe(path):
    r = namespace['observe'](path)
    b = path.read_bytes()
    off = struct.unpack_from('<I', b, 32)[0]
    stride, count = struct.unpack_from('<HH', b, 46)
    sections = [struct.unpack_from('<10I', b, off + i*stride) for i in range(count)]
    dynamic, = [s for s in sections if s[1] == 6]
    pool = sections[dynamic[6]]
    pool = b[pool[4]:pool[4]+pool[5]]
    linked = []
    for at in range(dynamic[4], dynamic[4]+dynamic[5], 8):
        tag, value = struct.unpack_from('<II', b, at)
        if tag == 0:
            break
        if tag == 1:
            linked.append(pool[value:pool.index(0, value)].decode())
    return {'sha256': r['sha256'], 'nominal': linked, 'mapped': r['needed']}
if a.prefix:
    assert a.lean
    for name, row in json.loads(gzip.decompress(Path(__file__).with_name('normal42.gz').read_bytes())).items():
        pos = a.prefix.joinpath(*name.split('.'))
        for ext, h in {'.lean': row['source'], **row['facets']}.items():
            assert hashlib.sha256(Path(str(pos)+ext).read_bytes()).hexdigest() == h, (name, ext)
requests = [('one', ['libfoo.so']), ('duplicate', ['libfoo.so', 'libfoo.so']),
            ('foo-bar', ['libfoo.so', 'libbar.so']), ('bar-foo', ['libbar.so', 'libfoo.so']),
            ('present', ['libc.so.6']), ('foo-libc', ['libfoo.so', 'libc.so.6']),
            ('libc-foo', ['libc.so.6', 'libfoo.so'])]
report = []
with tempfile.TemporaryDirectory(prefix='patchelf-add-matrix-') as tmp:
    root = Path(tmp)
    with tarfile.open(fileobj=io.BytesIO(git('fixtures.tar.gz')), mode='r:gz') as archive:
        archive.extractall(root/'inputs', filter='data')
    for name, entry in json.loads(git('manifest.json')).items():
        assert hashlib.sha256((root/'inputs'/name).read_bytes()).hexdigest() == entry['sha256']
    lanes = [(label, Path(tool).resolve()) for label, tool in (x.split('=', 1) for x in a.editor)]
    if a.prefix:
        lanes.append(('vm508', None))
    for label, tool in lanes:
        outdir = root/label
        outdir.mkdir()
        jobs, code = [], ['import Patchelf.Main', '#eval show IO Unit from do']
        for family in ['gnu', 'lld']:
            for page in ['ordinary', 'large']:
                for key, names in requests + [('reissue', ['libfoo.so'])]:
                    name = family+'-'+page+'-'+key
                    source = root/'inputs'/family/page if key != 'reissue' else outdir/(family+'-'+page+'-one')
                    # A failed first invocation has no same-editor reissue source.
                    if key == 'reissue' and tool and source.read_bytes() == b'SENTINEL':
                        report.append({'editor': label, 'case': name, 'not_run': 'own first ADD refused'})
                        continue
                    dest = outdir/name
                    argv = sum([['--add-needed', s] for s in names], []) + ['--output', str(dest), str(source)]
                    jobs.append((name, names, source, dest, argv))
                    if tool:
                        dest.write_bytes(b'SENTINEL')
                        old = source.read_bytes()
                        result = subprocess.run([str(tool), *argv], capture_output=True)
                        assert source.read_bytes() == old
                        code.append((result.returncode, result.stderr.decode()))
                    else:
                        code.extend([f'  IO.FS.writeBinFile {json.dumps(str(dest))} "SENTINEL".toUTF8',
                                     '  let rc ← _root_.main ['+','.join(json.dumps(s) for s in argv)+']',
                                     f'  IO.println s!"RESULT {name} {{rc}}"'])
        if not tool:
            program = root/'Cases.lean'
            program.write_text('\n'.join(code)+'\n')
            result = subprocess.run([str(a.lean), str(program)], env=dict(os.environ, LEAN_PATH=str(a.prefix)), capture_output=True, text=True)
            assert result.returncode == 0, result.stdout + result.stderr
            statuses = {name: int(rc) for name, rc in re.findall(r'RESULT (\S+) (\d+)', result.stdout)}
        for i, (name, names, source, dest, argv) in enumerate(jobs):
            rc = statuses[name] if not tool else code[i+2][0]
            before = observe(source)
            row = {'editor': label, 'case': name, 'exit': rc, 'before': before}
            if rc == 0:
                after = observe(dest)
                assert after['nominal'] == after['mapped'] == sorted(set(names)) + before['mapped']
                row['after'] = after
            else:
                assert dest.read_bytes() == b'SENTINEL'
                row['sentinel_preserved'] = True
            report.append(row)
a.output.write_text(json.dumps(report, indent=2)+'\n')
print('PASS:', len(report), 'case outcomes; refusals/not-run remain explicit')
