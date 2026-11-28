"""Run on the private packed-relative.sh link products using the three frozen editors."""
import hashlib
import os
from pathlib import Path
import resource
import shutil
import struct
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
baseline, frame, candidate = map(Path, sys.argv[1:])
old, new = '$ORIGIN/../original-provider-dir', '$ORIGIN/../lib'
soname = 'libcondaanswer.so.1'
raw = Path('pack').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '141aa6a7cbb1a2e0fd0193b3829bae2c623c037bab768381bd8b010a642d60f3'
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
for name, off, change in [('addend', 0xe48, lambda x: x+1),
                          ('at-versym', 0x6e0, lambda x: x | (1 << 57)),
                          ('at-debug', 0x6e0, lambda x: x | (1 << 13))]:
    data = bytearray(raw)
    struct.pack_into('<Q', data, off, change(struct.unpack_from('<Q', raw, off)[0]))
    assert sum(a != b for a, b in zip(raw, data)) == 1
    Path(name).write_bytes(data)
    Path(name).chmod(0o755)
sp.run(['/usr/bin/cc', '-Werror', '-shared', '-fPIC', here/'relr-read.c', '-ldl', '-o', 'relr-read.so'], check=True)


def publish(name, tool, label, expected):
    src = Path(name)
    dst = Path(name+'.'+label)
    outputs = []
    for printed in (False, True):
        dst.write_bytes(b'SENTINEL')
        result = sp.run([tool, *(['--print-rpath'] if printed else []), '--set-rpath', new, '--output', dst, src], capture_output=True)
        assert result.returncode == expected and result.stdout == ((old+'\n').encode() if printed else b''), result
        outputs.append(dst.read_bytes())
    assert outputs[0] == outputs[1] and (outputs[0] == b'SENTINEL') == bool(expected)
    return dst


def process(app, now, owner, name, code):
    env = {k: v for k, v in os.environ.items() if not k.startswith('LD_')}
    if now:
        env['LD_BIND_NOW'] = '1'
    if name != 'nopack':
        env['LD_PRELOAD'] = str(Path('relr-read.so').resolve())
    result = sp.run([app], env=env, capture_output=True)
    assert result.returncode == code, (app, name, now, result)
    if code == 127:
        assert owner.name.encode() in result.stderr
    if code == 73:
        assert result.stdout.decode().strip() == str(owner)
        if name != 'nopack':
            [line] = [s.split() for s in result.stderr.splitlines() if s.startswith(b'RELR ')]
            base, watched, debug_at = (int(x, 16) for x in line[1:4])
            assert watched-base == 0x30e48 + (name == 'addend') and debug_at == 0x20c78
            assert list(map(int, line[4:])) == ([0,1] if name == 'at-debug' else [1,0])


def installed(app, provider, name):
    for now in (False, True):
        if name == 'at-versym':
            process(app, now, provider, name, -11)
            continue
        process(app, now, provider, name, 73)
        provider.rename('withdrawn')
        process(app, now, provider, name, 127)
        Path('withdrawn').rename(provider)
        process(app, now, provider, name, 73)


for name in ('pack', 'nopack', 'addend', 'at-versym', 'at-debug'):
    supported = name not in ('at-versym', 'at-debug')
    broader = publish(name, baseline, 'f484', 0)
    publish(name, frame, '550d', 0 if name == 'nopack' else 1)
    actual = publish(name, candidate, 'candidate', 0 if supported else 1)
    if supported:
        assert actual.read_bytes() == broader.read_bytes()
    for edited, source in [(False, Path(name)), (True, actual if supported else broader)]:
        root = Path('case-'+name+str(edited)).resolve()
        app = root/'bin/request'
        provider = root/('lib' if edited else 'original-provider-dir')/soname
        app.parent.mkdir(parents=True)
        provider.parent.mkdir()
        shutil.copy2(source, app)
        app.chmod(0o755)
        shutil.copy2(Path('recipe/lib')/soname, provider)
        installed(app, provider, name)
        if edited and supported:
            previous = app.read_bytes()
            sp.run([candidate, '--set-rpath', new, app], check=True)
            assert app.read_bytes() == previous
            renamed = 'libcondaanswer.so.2'
            printed = sp.check_output([candidate, '--print-needed', '--replace-needed', soname, renamed, app]).splitlines()
            assert soname.encode() in printed
            provider.rename(provider.with_name(renamed))
            moved = root.with_name('moved-'+name)
            root.rename(moved)
            installed(moved/'bin/request', moved/'lib'/renamed, name)
    print(name, hashlib.sha256(Path(name).read_bytes()).hexdigest()[:16], 'published' if supported else 'declined')
