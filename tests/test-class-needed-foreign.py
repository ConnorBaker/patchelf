#!/usr/bin/env python3
"""Replay official cross-built i386/MIPS fixtures without editing their tree.

Usage: test-class-needed-foreign.py PATCHELF PRODUCTION_SUITE_ROOT
The root contains cross-{i386,mips}/automake/tests and usr/bin/qemu-*-static.
These are guest execution tests, not native execution or universal ELF proofs.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def observe(path):
    data = path.read_bytes()
    assert data[:6] == b'\x7fELF\x01\x01'
    phoff, shoff = struct.unpack_from('<II', data, 28)
    ps, pn, ss, sn, ni = struct.unpack_from('<HHHHH', data, 42)
    programs = [struct.unpack_from('<8I', data, phoff+i*ps) for i in range(pn)]
    sections = [struct.unpack_from('<10I', data, shoff+i*ss) for i in range(sn)]
    names = sections[ni][4]
    sections = {data[names+s[0]:].split(b'\0', 1)[0]: s for s in sections}
    dynamic, = [p for p in programs if p[0] == 2]
    rows = []
    for i in range(dynamic[4]//8):
        tag, value = struct.unpack_from('<II', data, dynamic[1]+8*i)
        if tag == 0:
            break
        rows.append((tag, value))
    pool = sections[b'.dynstr'][4]
    needed = [data[pool+v:].split(b'\0', 1)[0].decode() for t, v in rows if t == 1]
    def coordinate(tag):
        value, = [v for t, v in rows if t == tag]
        return value
    va, size = coordinate(5), coordinate(10)
    origins = [p[1]+va-p[2] for p in programs if p[0] == 1 and p[2] <= va and
               va+size <= p[2]+min(p[4], p[5])]
    origin, = origins
    assert origin+size <= len(data)
    runtime_pool = data[origin:origin+size]
    runtime_needed = []
    for tag, value in rows:
        if tag == 1:
            assert value < size and b'\0' in runtime_pool[value:]
            runtime_needed.append(runtime_pool[value:].split(b'\0', 1)[0].decode())
    assert runtime_needed == needed
    referents = [(dynamic[2]+i*8+v) % 2**32
                 for i, (t, v) in enumerate(rows) if t == 0x70000035]
    if b'.rld_map' in sections:
        assert all(v == sections[b'.rld_map'][3] for v in referents)
    return needed, referents, dynamic, programs


def main():
    binary, root = (Path(p).resolve() for p in sys.argv[1:])
    work = Path(tempfile.mkdtemp(prefix='patchelf-foreign-needed-'))
    cases = [
        ('i386', 'large-page', ['--add-needed', 'libfoo.so'], ['libfoo.so', 'libc.so.6'], 0),
        ('mips', 'main', ['--add-needed', 'libbar.so'], ['libbar.so', 'libfoo.so', 'libc.so.6'], 46),
        ('mips', 'main', ['--remove-needed', 'libfoo.so'], ['libc.so.6'], None),
        ('mips', 'main', ['--remove-needed', 'absent.so'], ['libfoo.so', 'libc.so.6'], 46),
        ('mips', 'main-missing-rld-map', ['--force-rpath', '--set-rpath', '/new/location'],
         ['libfoo.so', 'libc.so.6'], 46),
        ('mips', 'main-no-pie-rpath', ['--remove-rpath'], ['libfoo.so', 'libc.so.6'], 46),
        ('mips', 'main', ['--add-needed', 'libfoo.so', '--add-needed', 'libbar.so',
                          '--add-needed', 'libbar.so'],
         ['libbar.so', 'libfoo.so', 'libfoo.so', 'libc.so.6'], 46),
    ]
    pinned = {'i386': 'a98dc50bc354c9d0ae156ddc93c0b4f71d06434f458226e292c7b01281034edb',
              'mips': 'd6576db36bb94157601b75d8e6d8c5e3ffb0403a0c0811b9881bf17a1812e43d',
              'main-no-pie-rpath': 'bb7ea45aaaaead8a69531f520a0d2dec7ba3cb039af94a4405ed8de2a1b72e3e'}
    records = []
    for number, (arch, name, args, expected, guest_exit) in enumerate(cases):
        missing = name == 'main-missing-rld-map'
        source = root/f'cross-{arch}/automake/tests'/('main' if missing else name)
        assert sha(source) == pinned.get(name, pinned[arch]), 'official fixture identity changed'
        original_sha = sha(source)
        if missing:
            fixture = work/'main-without-rld-map'
            shutil.copy2(source, fixture)
            env = os.environ.copy()
            env['LD_LIBRARY_PATH'] = str(root/'cross-mips/prefix/usr/lib/aarch64-linux-gnu')
            subprocess.run([root/'cross-mips/prefix/usr/bin/mipsel-linux-gnu-objcopy',
                            '--remove-section', '.rld_map', fixture],
                           env=env, check=True, capture_output=True)
            source = fixture
        target = work/str(number)
        shutil.copy2(source, target)
        before = observe(source)
        run = subprocess.run([binary, *args, target], capture_output=True, text=True)
        record = dict(source=str(source), source_sha256=sha(source), original_sha256=original_sha, args=args,
                      exit=run.returncode, stderr=run.stderr)
        records.append(record)
        assert run.returncode == 0, record
        needed, refs, dynamic, programs = observe(target)
        assert needed == expected
        assert refs == before[1]
        if arch == 'mips':
            assert len(refs) == 1, 'official MIPS relative tag absent or duplicated'
        if arch == 'i386':
            assert any(p[0] == 1 and p[6] & 2 and p[2] <= dynamic[2] and
                       dynamic[2]+dynamic[4] <= p[2]+p[5] for p in programs)
        record.update(output_sha256=sha(target), needed=needed, referents=refs)
        if guest_exit is not None:
            cpu, triple = ('i386', 'i686-linux-gnu') if arch == 'i386' else ('mipsel', 'mipsel-linux-gnu')
            command = [root/f'usr/bin/qemu-{cpu}-static', '-L',
                       root/f'cross-{arch}/prefix/usr/{triple}', '-E',
                       f'LD_LIBRARY_PATH={root}/cross-{arch}/automake/tests', target]
            guest = subprocess.run(command, capture_output=True, text=True, timeout=30)
            record.update(guest_exit=guest.returncode, guest_stdout=guest.stdout, guest_stderr=guest.stderr)
            assert guest.returncode == guest_exit, record
            assert guest.stdout.strip() == ('Hello World' if arch == 'i386' else
                'Hello World\nThis is foo()!\nThis is bar()!\nResult is 46')
        # Missing required libfoo is intentionally structural-only; no execution claim.
    (work/'report.json').write_text(json.dumps(records, indent=2)+'\n')
    print(f'PASS: {len(cases)} official foreign NEEDED controls; report {work}/report.json')


if __name__ == '__main__':
    main()
