"""Measure an actual identity NEEDED request with overlapping file observers on Linux."""
import argparse
import gzip
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fixture(base, count):
    size = 1024 * 1024
    data = bytearray(base).ljust(size, b'\0')
    phoff, = struct.unpack_from('<Q', base, 32)
    stride, num = struct.unpack_from('<HH', base, 54)
    assert stride == 56 and len(base) < size
    start = (len(base) + 7) // 8 * 8
    old = base[phoff:phoff + num * stride]
    observer = struct.pack('<II6Q', 0x6ffaaeca, 4, 0, 0, 0, size, size, 1)
    table = old + observer * count
    assert start + len(table) < size
    data[start:start + len(table)] = table
    struct.pack_into('<Q', data, 32, start)
    struct.pack_into('<H', data, 56, num + count)
    return data


def peak(exe, path):
    with tempfile.TemporaryFile() as output:
        process = subprocess.Popen([exe, '--remove-needed', 'absent', path],
                                   stdout=output, stderr=output)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        assert process.returncode == 0 and output.read() == b''
        return usage.ru_maxrss


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('shared', type=Path)
    ap.add_argument('eager', type=Path)
    api = ap.parse_args()
    tools = {'shared': api.shared.resolve(), 'eager': api.eager.resolve()}
    here = Path(__file__).resolve().parent
    base = gzip.decompress((here / 'base-elf.gz').read_bytes())
    assert sha(base) == '3334e826ebb8b1390160fee915850781200b0d43207d29f56d3b24adaebc1d10'
    results = []
    with tempfile.TemporaryDirectory() as d:
        for n in [0, 24, 72]:
            path = Path(d, 'input.so')
            path.write_bytes(fixture(base, n))
            before = sha(path.read_bytes())
            samples = {name: [] for name in tools}
            for i in range(3):
                order = tools if i % 2 == 0 else reversed(tools)
                for name in order:
                    samples[name].append(peak(tools[name], path))
            assert sha(path.read_bytes()) == before
            results.append(dict(count=n, input_sha256=before, peak_rss_kib=samples,
                                medians_kib={k: statistics.median(v) for k, v in samples.items()}))
    print(json.dumps(dict(root='0bb11a23a0bee484d17eecdb6bbaff53cc2f2faf',
                          sdk='leanprover/lean4:v4.29.1', os=platform.system(),
                          arch=platform.machine(), kernel=platform.release(),
                          executable_sha256={k: sha(v.read_bytes()) for k, v in tools.items()},
                          diff_sha256=sha((here / 'eager.patch').read_bytes()), results=results), indent=2))


if __name__ == '__main__':
    main()
