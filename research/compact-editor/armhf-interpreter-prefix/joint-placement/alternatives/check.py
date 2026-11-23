"""Replay the two research callers using the parent packet's independent ELF reader."""
import argparse
from pathlib import Path
import runpy
import struct
import tempfile

parent = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'replay.py'))
Elf, call, digest = (parent[k] for k in ('Elf', 'call', 'digest'))
name, path = (parent[k].decode() for k in ('INTERP', 'RUNPATH'))
queries = ['--print-interpreter', '--print-rpath', '--print-needed']
before = b'/lib/ld-linux.so.2\n\nlibc.so.6\n'


def source_variant(original, case):
    b = bytearray(original)
    if case in ('overlap', 'disjoint'):
        # On the pinned GNU input the main program returns *(relocatedPointer + 1).
        struct.pack_into('<II', b, 0x298, 0x8049650, 8)
        struct.pack_into('<I', b, 0x650, 0x8048225 if case == 'overlap' else 0x8048264)
        if case == 'overlap':
            b[549:551] = b'lQ'
        b[0x320:0x32a] = bytes.fromhex('a1509604080fb64001c3')
    if case == 'whole':
        # Existing static symtab local object at row 41 now subscribes to the old pool.
        row = 0x15ac + 41 * 16
        assert b[row + 12] & 15 == 1
        struct.pack_into('<II', b, row + 4, 0x8048224, 74)
        struct.pack_into('<H', b, row + 14, 0xfff1)
    return bytes(b)


def experiment(c, w):
    source = c.source.read_bytes()
    assert digest(source) == parent['SOURCE']
    old, out = w / 'source', w / 'output'
    q = [c.qemu, '-L', c.guest]
    for case in ('original', 'overlap', 'disjoint', 'whole', 'stored'):
        old.write_bytes(source_variant(source, case))
        old.chmod(0o755)
        old_value = {'overlap': 81, 'disjoint': 76}.get(case, 0)
        assert call([*q, '-E', 'LD_LIBRARY_PATH=/foo', old]).returncode == old_value
        assert call([*q, old]).returncode == 127
        requested = 'libc.so.6' if case == 'stored' else path
        for choice, tool in [('released', c.released), ('adjacent', c.adjacent), ('selected', c.selected)]:
            if tool is None:
                continue
            out.write_bytes(b'sentinel')
            out.chmod(0o755)
            r = call([tool, *queries, '--page-size', '4096', '--set-interpreter', name,
                      '--set-rpath', requested, '--output', out, old])
            if choice == 'released' and case in ('whole', 'stored'):
                assert r.returncode and r.stdout == before.splitlines(keepends=True)[0]
                assert out.read_bytes() == b'sentinel'
                print(choice, case, 'refused', r.stderr.decode().strip())
                continue
            assert r.returncode == 0 and r.stdout == before and not r.stderr, r
            data = out.read_bytes()
            fresh = Elf(data)
            assert fresh.interp() == name.encode()
            (pos, n), names = fresh.strings()
            assert names == [(29, requested), (1, 'libc.so.6')]
            assert call([tool, *queries, out]).stdout == f'{name}\n{requested}\nlibc.so.6\n'.encode()
            slot = fresh.program(3)[1][1]
            expected_slot = {'released': 564 if case == 'overlap' else 548,
                             'adjacent': pos+n, 'selected': 8480}[choice]
            assert slot == expected_slot
            if case != 'stored':
                assert len(data) == (8581 if choice == 'released' else 8608)
            if case == 'whole':
                assert data[548:622] == old.read_bytes()[548:622]
            guest = call([*q, *(['-E', 'LD_LIBRARY_PATH=/foo'] if case == 'stored' else []), out])
            assert guest.returncode == old_value and guest.stdout == (b'Hello world\n' if old_value == 0 else b''), guest
            print(choice, case, 'bytes', len(data), 'interp', slot, 'guest', guest.returncode, digest(data))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--selected', type=Path, help='Integrated a70b1b2cb command')
    for arg in ('source', 'qemu', 'guest', 'released', 'adjacent'):
        parser.add_argument('--' + arg, type=Path, required=True)
    with tempfile.TemporaryDirectory() as scratch:
        experiment(parser.parse_args(), Path(scratch))
