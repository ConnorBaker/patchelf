#!/usr/bin/env python3
"""Six native controls; requires explicit binaries and a fresh destination."""
import argparse
import ctypes
import hashlib
import json
import pathlib
import re
import subprocess

p = argparse.ArgumentParser()
p.add_argument('--official', required=True)
p.add_argument('--lean', required=True)
p.add_argument('--out', required=True)
p.add_argument('--cc', required=True)
a = p.parse_args()
out = pathlib.Path(a.out).resolve()
out.mkdir(exist_ok=False, parents=True)
root = pathlib.Path(__file__).resolve().parent
sha = lambda f: hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
old = '/nix/store/' + '0' * 32 + '-obsolete-only/lib'
for f in ('fixture.c', 'versions.map'):
    (out / f).write_bytes((root / f).read_bytes())
source = out / 'source.so'
compile_cmd = [a.cc, '-shared', '-fPIC', str(out / 'fixture.c'),
               '-Wl,--version-script=' + str(out / 'versions.map'),
               '-Wl,-rpath,' + old, '-o', str(source)]
subprocess.run(compile_cmd, check=True)
report = {'compile': compile_cmd, 'old_path': old,
          'source_sha256': sha(source), 'binaries': {}, 'cases': []}
for label, binary in [('official', a.official), ('lean', a.lean)]:
    report['binaries'][label] = {'path': binary, 'sha256': sha(binary),
        'version': subprocess.run([binary, '--version'], capture_output=True, text=True, check=True).stdout}
    for name, args in [('set', ['--set-rpath', '/other']),
                       ('shrink', ['--shrink-rpath']),
                       ('remove', ['--remove-rpath'])]:
        target = out / (label + '-' + name + '.so')
        cmd = [binary, *args, '--output', str(target), str(source)]
        run = subprocess.run(cmd, capture_output=True, text=True)
        record = {'label': label + '-' + name, 'argv': cmd, 'exit': run.returncode,
                  'stdout': run.stdout, 'stderr': run.stderr}
        if run.returncode == 0:
            data = target.read_bytes()
            record.update(sha256=sha(target), size=len(data),
                old_path_offsets=[m.start() for m in re.finditer(re.escape(old.encode()), data)],
                old_nix_hash_fragment_offsets=[m.start() for m in re.finditer(b'0' * 32, data)],
                nix_store_literals=[x.decode() for x in re.findall(
                    rb'/nix/store/[0123456789abcdfghijklmnpqrsvwxyz]{32}-[A-Za-z0-9+._?=-]+', data)])
            elf = subprocess.run(['readelf', '-aW', str(target)], capture_output=True, text=True, check=True)
            (out / (label + '-' + name + '.readelf.txt')).write_text(elf.stdout)
            record['path_rows'] = [line.strip() for line in elf.stdout.splitlines()
                                   if '(RUNPATH)' in line or '(RPATH)' in line]
            try:
                record['exported_result'] = ctypes.CDLL(str(target)).exported()
            except Exception as exc:
                record['dlopen_error'] = str(exc)
        report['cases'].append(record)
report['source_unchanged'] = sha(source) == report['source_sha256']
(out / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
if not report['source_unchanged'] or any(c['exit'] or c.get('exported_result') != 42 for c in report['cases']):
    raise SystemExit(1)
