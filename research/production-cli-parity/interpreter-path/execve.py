"""Exercise PT_INTERP as a literal Linux pathname under two distinguishable spellings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

def interpreter(data):
    if data[:4] != b'\x7fELF' or data[4:6] != bytes([2, 1]):
        raise ValueError('fixture must be ELF64 little endian')
    start, = struct.unpack_from('<Q', data, 32)
    stride, count = struct.unpack_from('<HH', data, 54)
    names = []
    for idx in range(count):
        tag, _, offset, _, _, size, _, _ = struct.unpack_from('<IIQQQQQQ', data, start + idx * stride)
        if tag == 3:
            value = data[offset:offset + size]
            if len(value) != size or not value.endswith(b'\0'):
                raise ValueError('invalid PT_INTERP extent')
            names.append(value.split(b'\0', 1)[0])
    name, = names
    return name

def execute(path):
    try:
        result = subprocess.run([path], capture_output=True, timeout=10)
    except OSError as error:
        return {'errno': error.errno}
    return {'exit': result.returncode}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
for arg in ('editor', 'source', 'out'):
    parser.add_argument('--' + arg, type=Path, required=True)
a = parser.parse_args()
out = a.out.resolve()
out.mkdir()
original = digest(a.source)
initial = interpreter(a.source.read_bytes())
names = {'raw': b'ld-\xff', 'utf8': b'ld-\xef\xbf\xbd'}
rows = {}
for key, basename in names.items():
    name = os.fsencode(out) + b'/' + basename
    os.symlink(initial, name)
    try:
        target = out / ('edited-' + key)
        cmd = subprocess.run([a.editor, '--set-interpreter', name, '--output', target, a.source],
                             capture_output=True, timeout=30)
        row = {'edit_status': cmd.returncode, 'requested': basename.hex()}
        if cmd.returncode == 0:
            elected = interpreter(target.read_bytes())
            row['elected'] = os.path.basename(elected).hex()
            row['exact_name'] = elected == name
            row['execve'] = execute(target)
        else:
            row['stderr'] = cmd.stderr.decode(errors='backslashreplace')
        rows[key] = row
    finally:
        os.unlink(name)
assert original == digest(a.source)
print(json.dumps({'editor_sha256': digest(a.editor), 'source_sha256': original,
                  'initial_interpreter': os.fsdecode(initial), 'tests': rows}, indent=2))
