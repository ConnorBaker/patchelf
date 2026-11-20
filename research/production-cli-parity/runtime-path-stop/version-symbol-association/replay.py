#!/usr/bin/env python3
"""Compiler-produced two-version DSO; one-byte emitted-target observer challenge."""
import argparse, hashlib, json, os, shutil, struct, subprocess
from pathlib import Path

a = argparse.ArgumentParser(description=__doc__)
a.add_argument('--editor', type=Path, required=True)
a.add_argument('--lean', type=Path, required=True)
a.add_argument('--imports', type=Path, required=True)
a.add_argument('--cli-imports', type=Path, required=True)
a.add_argument('--source-root', type=Path, required=True, help='observer production lean source root')
a.add_argument('--cc', default='cc')
a.add_argument('--out', type=Path, required=True)
a = a.parse_args()
p = a.out.resolve()
p.mkdir()
here = Path(__file__).resolve().parent
records = []
env = dict(os.environ, LEAN_PATH=f'{a.imports.resolve()}:{a.cli_imports.resolve()}')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(argv, **kwargs):
    argv = list(map(str, argv))
    r = subprocess.run(argv, cwd=p, capture_output=True, text=True, **kwargs)
    records.append(dict(argv=argv, exit=r.returncode, stdout=r.stdout, stderr=r.stderr))
    (p/'commands.json').write_text(json.dumps(records, indent=2)+'\n')
    assert r.returncode == 0, records[-1]
    return r.stdout

for name in ['api.c', 'api.map', 'consumer.c']:
    shutil.copyfile(here/name, p/name)
for name in ['old', 'new']:
    (p/name).mkdir()
run([a.cc, '--version'])
run([a.cc, '-shared', '-fPIC', '-nostdlib', '-Wl,--version-script=api.map',
     '-Wl,-soname,libhiapi.so', '-o', 'old/libhiapi.so', 'api.c'])
shutil.copyfile(p/'old/libhiapi.so', p/'new/libhiapi.so')
run([a.cc, '-shared', '-fPIC', '-nostdlib', '-Wl,--hash-style=both',
     '-Wl,--disable-new-dtags', '-Wl,-rpath,$ORIGIN/old', '-Lold',
     '-o', 'source.so', 'consumer.c', '-lhiapi'])
run([a.editor.resolve(), '--set-rpath', '$ORIGIN/new', '--output', 'emitted.so', 'source.so'])
original = (p/'emitted.so').read_bytes()
b = bytearray(original)
assert b[:6] == b'\x7fELF\x02\x01'
ph = struct.unpack_from('<Q', b, 32)[0]
pw, pn = struct.unpack_from('<HH', b, 54)
rows = [struct.unpack_from('<II6Q', b, ph+i*pw) for i in range(pn)]
dyn = next(row for row in rows if row[0] == 2)
tags = {}
for pos in range(dyn[2], dyn[2]+dyn[5], 16):
    tag, val = struct.unpack_from('<QQ', b, pos)
    if tag == 0:
        break
    assert tag not in tags or tag == 1
    tags[tag] = val

def offset(address):
    hits = [row[2]+address-row[3] for row in rows
            if row[0] == 1 and row[3] <= address < row[3]+row[5]]
    assert len(hits) == 1, hits
    return hits[0]

pool, symbols, versions = [offset(tags[t]) for t in [5, 6, 0x6ffffff0]]
assert tags[11] == 24
# SysV nchain gives the actual generated symbol count, avoiding a guessed bound.
count = struct.unpack_from('<I', b, offset(tags[4])+4)[0]
ordinals = {}
for i in range(count):
    code = struct.unpack_from('<I', b, symbols+i*24)[0]
    assert code < tags[10]
    name = bytes(b[pool+code:pool+tags[10]]).split(b'\0', 1)[0]
    if name in [b'api', b'anchor']:
        ordinals[name.decode()] = i
api, anchor = [ordinals[n] for n in ['api', 'anchor']]
old = struct.unpack_from('<H', b, versions+api*2)[0]
new = struct.unpack_from('<H', b, versions+anchor*2)[0]
assert old > 1 and new > 1 and old != new
struct.pack_into('<H', b, versions+api*2, new)
(p/'mutant.so').write_bytes(b)
changed = [i for i, (x, y) in enumerate(zip(original, b)) if x != y]
assert changed == [versions+api*2], changed
native = {}
for name, expected in [('source.so', 35), ('emitted.so', 35), ('mutant.so', 88)]:
    value = run(['python3', '-c',
                 'import ctypes,os,sys;print(ctypes.CDLL(sys.argv[1],mode=os.RTLD_NOW|os.RTLD_LOCAL).answer())',
                 p/name]).strip()
    assert value == str(expected), (name, value)
    native[name] = int(value)
    (p/(name+'.readelf')).write_text(run(['readelf', '--dyn-syms', '--version-info', p/name]))
checks = []
for source, target in [('source.so', 'emitted.so'), ('emitted.so', 'mutant.so'), ('source.so', 'mutant.so')]:
    result = run([a.lean.resolve(), '--run', here/'Probe.lean', p/source, p/target, '$ORIGIN/new'], env=env)
    assert result.strip() == 'Except.ok "same requirements; complete check accepted"', result
    checks.append(dict(source=source, target=target, result=result))
source_pins = {}
for name in ['CLI/PathOccurrences', 'Elf/PathVersionNeeds', 'Elf/MappedRequirements',
             'Elf/MappedPathSet', 'Elf/VersionReference', 'Elf/PathSymbolNames']:
    f = a.source_root/'Patchelf'/(name+'.lean')
    source_pins[str(f)] = sha(f)
artifacts = {}
for name in ['Patchelf/CLI/PathOccurrences.olean', 'Patchelf/Elf/PathVersionNeeds.olean',
             'Patchelf/Elf/MappedRequirements.olean']:
    f = a.imports/name
    artifacts[str(f)] = sha(f)
report = dict(scope='Target-mutation observer insufficiency; normal setter itself preserves35',
              editor_sha256=sha(a.editor), lean_sha256=sha(a.lean), source_pins=source_pins,
              artifacts=artifacts, native=native, checks=checks,
              mutation=dict(symbol=api, other_symbol=anchor, halfword=versions+api*2,
                            old=old, new=new, changed=changed),
              files={str(f.relative_to(p)):sha(f) for f in p.rglob('*') if f.is_file()},
              commands=records)
(p/'report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(dict(native=native, checks=len(checks), changed=changed)))
