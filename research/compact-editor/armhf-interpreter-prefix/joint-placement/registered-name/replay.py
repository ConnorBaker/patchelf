"""Compare kernel pathname, registered loader name, and an independently mapped byte."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
interp = runpy.run_path(str(ROOT / 'research/production-cli-parity/interpreter-path/glibc-loader-alias/replay.py'))['interp']


def check(editor, file, name, kernel, mapped, certificate, prefix_affine):
    command = ['lake', 'env', 'lean', '--run', HERE / 'Check.lean', name, file]
    text = subprocess.check_output(command, cwd=editor, text=True)
    assert f'kernel={kernel} registered={mapped} ' in text, text
    assert f'originalProof={str(certificate).lower()} ' in text, text
    assert ('prefixAffine=none ' not in text) == prefix_affine, text
    print(text.strip())


def rounded(size):
    return (size + 65535) // 65536 * 65536


def native(editor, work):
    assert os.sysconf('SC_PAGE_SIZE') == 4096
    host = Path('/bin/sh').read_bytes()
    _, pos, _, width = interp(host)
    loader = Path(os.fsdecode(host[pos:pos + width - 1])).resolve(strict=True)
    a, b = work / 'A', work / 'B'
    guest = work / 'guest'
    subprocess.run(['cc', '-no-pie', HERE / 'guest.c', '-ldl', '-Wl,--dynamic-linker=' + str(b),
                    '-o', guest], check=True)
    src = guest.read_bytes()
    header, _, _, width = interp(src)
    ph = struct.unpack_from('<Q', src, 32)[0]
    stride, count = struct.unpack_from('<HH', src, 54)
    rows = [(i, struct.unpack_from('<II6Q', src, i)) for i in range(ph, ph + stride * count, stride)]
    loads = [r for _, r in rows if r[0] == 1]
    first, later, other = [i for i, r in rows if r[0] in (0x6474e550, 0x6474e551, 0x6474e552)]
    origin = rounded(len(src))
    va = rounded(max(r[3] + r[6] for r in loads)) + 65536
    alias = va + 131072 + 4096
    # Only the final letter and NUL are on the second 4 KiB page.
    start = 4096 - (width - 2)
    for label, target in [('shadow-A', a), ('shadow-B', b), ('worlds-differ', a)]:
        data = bytearray(src.ljust(origin + 131072, b'\0'))
        data[origin + start:origin + start + width] = os.fsencode(b) + b'\0'
        second = origin + 65536 + start
        data[second:second + width] = os.fsencode(target) + b'\0'
        if label == 'worlds-differ':
            data[second] = ord('!')
        for row, offset, address, extent in [(first, origin, va, 8192),
                                              (later, origin + 65536 + 4096, va + 4096, 4096),
                                              (other, origin + 4096, alias, 4096)]:
            struct.pack_into('<II6Q', data, row, 1, 4, offset, address, address, extent, extent, 4096)
        struct.pack_into('<QQ', data, header + 16, va + start, va + start)
        file = work / label
        file.write_bytes(data)
        file.chmod(0o755)
        b.symlink_to(loader)
        result = subprocess.check_output([file, a, b, str(alias)], text=True, timeout=5)
        assert result.splitlines() == ['original alias B', *(['loader', 'absent'] if target == a else ['absent', 'loader'])]
        print(label, result.splitlines())
        check(editor, file, target, b, 'absent' if label == 'worlds-differ' else target, label != 'worlds-differ', False)


def tight(editor, work, source):
    data = bytearray(source.read_bytes())
    ph = struct.unpack_from('<I', data, 28)[0]
    stride, count = struct.unpack_from('<HH', data, 42)
    rows = [(i, struct.unpack_from('<8I', data, i)) for i in range(ph, ph + stride * count, stride)]
    (p, interp_row), = [(i, r) for i, r in rows if r[0] == 3]
    pos, va = interp_row[1:3]
    name = data[pos:].split(b'\0', 1)[0].decode()
    wire = len(name) + 1
    assert (len(data), pos, wire, data[pos + 524], data[pos + 268]) == (8975, 8362, 27, 0, 73)
    (idx, load), = [(i, r) for i, r in rows if r[0] == 1 and r[2] <= va < r[2] + r[4]]
    size = pos + wire - load[1]
    struct.pack_into('<II', data, idx + 16, size, size)
    for width in (525, 269):
        struct.pack_into('<I', data, p + 16, width)
        file = work / f'tight-{width}'
        file.write_bytes(data)
        check(editor, file, name, name if width == 525 else 'absent', name, True, True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path, help='built editor package with reader.patch applied')
    parser.add_argument('--mipsel', type=Path, help='8975-byte joint-placement result')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='elf-registered-name-') as tmp:
        native(args.editor.resolve(), Path(tmp))
        if args.mipsel:
            tight(args.editor.resolve(), Path(tmp), args.mipsel)
