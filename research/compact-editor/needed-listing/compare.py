"""Replay the named dependency and split-cache observations on four supplied executables."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'editor/tests'))
import comparison as c


def observe(tool, *args, work):
    result = c.run([tool, *args], ok=False, text=False)
    streams = [b.decode('ascii', 'backslashreplace').replace(str(work), '<work>')
               for b in (result.stdout, result.stderr)]
    return [result.returncode, *streams]


def cached_split(upstream, work):
    cached = work / 'cached'
    c.run([upstream, '--build-resolution-cache', '--output', cached, work/'stored'])
    data = bytearray(cached.read_bytes())
    pool, _, _ = c.dynamic(data)
    shoff, stride, rows = c.sections(data)
    dynamic, = (s for s in rows if s[1] == 6)
    named = list(rows[dynamic[6]])
    named[4] = len(data)
    data.extend(pool.replace(c.OLD.encode(), b'libother.so'))
    newsh = len(data) + (-len(data)) % 8
    table = bytearray(data[shoff:shoff+stride*len(rows)])
    table.extend(table[stride:2*stride])
    struct.pack_into('<IIQQQQIIQQ', table, stride, *named)
    data.extend(bytes(newsh-len(data)) + table)
    struct.pack_into('<Q', data, 40, newsh)
    struct.pack_into('<H', data, 60, len(rows)+1)
    dest = work/'split-cache'
    dest.write_bytes(data)
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('upstream', 'base', 'proposed', 'wrong_query_for_invalidation'):
        parser.add_argument(key, type=Path)
    tools = {k:v.resolve() for k,v in vars(parser.parse_args()).items()}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        c.libraries(work)
        c.needed_listing(tools['upstream'], tools['proposed'], work)
        def read(tool, *args):
            return observe(tool, *args, work=work)
        results = {}
        for name in ('stored', 'needed-names', 'needed-stopped', 'needed-exhausted', 'needed-late-error'):
            path = work/name
            results[name] = {k:read(t, '--print-needed', path) for k,t in tools.items()}
            results[name]['native_call'] = read(work/'load', path)
        split = cached_split(tools['upstream'], work)
        for label, tool in tools.items():
            dest = work/('cm-'+label)
            dest.write_bytes(b'pre-existing')
            results['cached-'+label] = {
                'q':read(tool, '--print-needed', split),
                'print_remove':read(tool, '--print-needed', '--remove-needed', 'libother.so', '--output', dest, split),
                'same':dest.read_bytes()==split.read_bytes(),
                'bytes':dest.stat().st_size,
                'final_needed':read(tool, '--print-needed', dest),
                'final_call':read(work/'load', dest),
                'final_note':'NixOS' if 'NixOS' in c.run(['readelf','-nW',dest]).stdout else 'absent'}
        results['cache-split-call'] = read(work/'load', split)
        print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
