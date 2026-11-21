"""Compare the ordinary FORCE command for every SONAME suffix of one installed RPATH."""
import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def dynamic(data):
    assert data[:6] == b'\x7fELF\x02\x01'
    phoff, = struct.unpack_from('<Q', data, 32)
    phentsize, phnum = struct.unpack_from('<HH', data, 54)
    headers = [struct.unpack_from('<IIQQQQQQ', data, phoff + i * phentsize)
               for i in range(phnum)]
    dyn, = [h for h in headers if h[0] == 2]
    rows = []
    for offset in range(dyn[2], dyn[2] + dyn[5], 16):
        tag, value = struct.unpack_from('<QQ', data, offset)
        if tag == 0:
            break
        rows.append((tag, value, offset + 8))

    def only(tag):
        [row] = [r for r in rows if r[0] == tag]
        return row

    addr = only(5)[1]
    length = only(10)[1]
    [pool] = [h[2] + addr - h[3] for h in headers
              if h[0] == 1 and h[3] <= addr and addr + length <= h[3] + h[5]]

    def name(tag):
        index = only(tag)[1]
        return data[pool + index:data.index(0, pool + index, pool + length)].decode('ascii')

    return only, name, pool


def apply(editor, source, dest, path):
    subprocess.run([editor, '--force-rpath', '--set-rpath', path, '--output', dest, source], check=True)
    return dest.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ['original', 'selected', 'upstream']:
        parser.add_argument(option, type=Path)
    args = parser.parse_args()
    original = args.original.read_bytes()
    old, old_name, old_pool = dynamic(original)
    path = old_name(15)
    assert path == '$ORIGIN/'
    requested = '$ORIGIN/../lib'
    report = {'original_sha256': digest(original), 'selected_sha256': digest(args.selected.read_bytes()),
              'upstream_sha256': digest(args.upstream.read_bytes()), 'request': requested, 'cases': []}
    with tempfile.TemporaryDirectory(prefix='patchelf-suffix-check-') as tmp:
        for start in range(len(path) + 1):
            src = bytearray(original)
            struct.pack_into('<Q', src, old(14)[2], old(15)[1] + start)
            assert dynamic(src)[1](14) == path[start:]
            source = Path(tmp) / 'source'
            source.write_bytes(src)
            case = {'start': start, 'before_soname': path[start:], 'source_sha256': digest(src)}
            for role in ['selected', 'upstream']:
                dest = Path(tmp) / f'{role}-{start}'
                out = apply(getattr(args, role), source, dest, requested)
                _, name, pool = dynamic(out)
                assert name(15) == requested
                i = old(15)[1]
                width = len(path) + 1
                case[role] = {'soname': name(14), 'rpath': name(15), 'size': len(out),
                              'old_file_bytes_at_original_index': out[old_pool+i:old_pool+i+width].hex(),
                              'current_pool_bytes_at_original_index': out[pool+i:pool+i+width].hex(),
                              'target_sha256': digest(out)}
                assert source.read_bytes() == src
            for role in ['selected', 'upstream']:
                assert case[role]['soname'] == path[start:]
            expected = ('X' * start + path[start:]).encode() + b'\0'
            assert bytes.fromhex(case['selected']['current_pool_bytes_at_original_index']) == expected
            assert bytes.fromhex(case['upstream']['current_pool_bytes_at_original_index']) == path.encode() + b'\0'
            report['cases'].append(case)
        # The designated erase byte can already be the entire old spelling.
        src = bytearray(original)
        i = old(15)[1]
        marker = b'X' * len(path)
        src[old_pool+i:old_pool+i+len(path)] = marker
        source.write_bytes(src)
        collision = {'source_sha256': digest(src), 'source_occurrences': src.count(marker + bytes(1))}
        for role in ['selected', 'upstream']:
            out = apply(getattr(args, role), source, Path(tmp) / f'{role}-collision', requested)
            _, name, pool = dynamic(out)
            assert name(15) == requested and name(14) == old_name(14)
            assert out[pool+i:pool+i+len(marker)+1] == marker + bytes(1)
            collision[role] = {'target_sha256': digest(out), 'old_occurrences': out.count(marker + bytes(1)),
                               'rpath': name(15), 'soname': name(14)}
            assert source.read_bytes() == src
        assert collision['source_occurrences'] == 1
        assert [collision[role]['old_occurrences'] for role in ['selected', 'upstream']] == [2, 1]
        report['marker_collision'] = collision
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
