"""Exercise the source-pinned Lean observers. Run with LEAN_PATH and the pinned mathlib environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

def padded_hash(source, bucket=0):
    data = bytearray(source)
    phoff, shoff = struct.unpack_from('<QQ', data, 32)
    phnum = struct.unpack_from('<H', data, 56)[0]
    shnum = struct.unpack_from('<H', data, 60)[0]
    headers = [phoff+i*56 for i in range(phnum)]
    loads = [p for p in headers if struct.unpack_from('<I', data, p)[0] == 1]
    load = max(loads, key=lambda p: struct.unpack_from('<Q', data, p+16)[0])
    offset, address, _, _, memsz = struct.unpack_from('<5Q', data, load+8)
    dyn = next(p for p in headers if struct.unpack_from('<I', data, p)[0] == 2)
    dyn_off = struct.unpack_from('<Q', data, dyn+8)[0]
    dyn_len = struct.unpack_from('<Q', data, dyn+32)[0]
    tag = next(p for p in range(dyn_off, dyn_off+dyn_len, 16)
               if struct.unpack_from('<Q', data, p)[0] == 0x6ffffef5)
    section = next(p for p in range(shoff, shoff+64*shnum, 64)
                   if struct.unpack_from('<I', data, p+4)[0] == 0x6ffffff6)
    start = (max(len(data), offset+memsz)+7)//8*8
    va = address+start-offset
    data.extend(bytes(start-len(data)))
    data.extend(struct.pack('<IIIIQI', 1, 1, 1, 0, 2**64-1, bucket))
    struct.pack_into('<QQ', data, load+32, len(data)-offset, len(data)-offset)
    struct.pack_into('<Q', data, tag+8, va)
    struct.pack_into('<QQQ', data, section+16, va, start, 28)
    return data

def build(args, here, imports):
    catalogue = json.loads((here/'source-cost.json').read_text())
    order = ['RuntimeEmptyGNU','EmptyGNUMain','EmptyGNUComparison','EmptyGNUComparisonMain']
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    for module, pin in catalogue['source_authority'].items():
        if module in order:
            assert sha(here/(module+'.lean')) == pin['source'], module
        else:
            artifact = (args.parent_imports/(module+'.olean')).resolve()
            assert sha(artifact) == pin['artifact'], module
            (imports/(module+'.olean')).symlink_to(artifact)
    env = dict(os.environ, LEAN_PATH=str(imports))
    for module in order:
        command = [args.lake, 'env', 'lean', '-DmaxHeartbeats=200000', '-R', str(here),
                   '-o', str(imports/(module+'.olean')), str(here/(module+'.lean'))]
        proc = subprocess.run(command, cwd=args.mathlib, capture_output=True, text=True, env=env)
        assert proc.returncode == 0 and 'warning:' not in proc.stdout+proc.stderr, proc.stdout+proc.stderr
    return env

def run(args, imports):
    here = Path(__file__).resolve().parent
    env = build(args, here, imports)
    results = []
    def observe(path, module, expected, accepts, *extra):
        cmd = [args.lake, 'env', 'lean', '--run', str(here/(module+'.lean')), *extra, str(path)]
        run = subprocess.run(cmd, cwd=args.mathlib, capture_output=True, text=True, check=False, env=env)
        output = (run.stdout+run.stderr).strip()
        assert (run.returncode == 0) == accepts and expected in output, (path, cmd, output)
        results.append(dict(input=path.name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            module=module, arguments=list(extra), exit=run.returncode, output=output))
    for path in (args.system/'true', args.system/'apt', args.system/'bluetooth-sendto'):
        observe(path, 'EmptyGNUMain', '[]', True)
        observe(path, 'EmptyGNUComparisonMain', 'all-query agreement', True, 'compare')
        observe(path, 'EmptyGNUComparisonMain', 'chain words=', True, 'geometry')
    observe(args.system/'ls', 'EmptyGNUMain', 'outside one-bucket', False)
    with tempfile.TemporaryDirectory() as tmp:
        for bucket in (0, 1):
            path = Path(tmp)/f'gnu-at-eof-bucket-{bucket}'
            path.write_bytes(padded_hash((args.system/'true').read_bytes(),bucket))
            observe(path, 'EmptyGNUMain', 'nonempty GNU bucket' if bucket else '[]', not bucket)
            observe(path, 'EmptyGNUComparisonMain', 'gnuGeometry: virtual range has no unique file-backed LOAD mapping', False, 'geometry')
            observe(path, 'EmptyGNUComparisonMain', 'unique file-backed LOAD mapping', False, 'compare')
    expected = json.loads((here/'controls.json').read_text())
    if results != expected:
        raise RuntimeError('source hashes or results differ from recorded cases')
    return results

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--lake', required=True)
    p.add_argument('--mathlib', type=Path, required=True)
    p.add_argument('--system', type=Path, default=Path('/usr/bin'))
    p.add_argument('--parent-imports', type=Path, required=True)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(run(p.parse_args(), Path(scratch)), indent=2))
