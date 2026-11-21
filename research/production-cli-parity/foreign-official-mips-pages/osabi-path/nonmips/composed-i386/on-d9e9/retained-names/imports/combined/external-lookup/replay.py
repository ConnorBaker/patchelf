"""Run with a coherent fe6e LEAN_PATH and the pinned guest loader/QEMU."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
lean, qemu, loader = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
digest = lambda data: hashlib.sha256(data).hexdigest()
assert digest(loader.read_bytes()) == '2475ee4a5f8337f1d64054826f7867725709aaf500a74c171ee5e084b8ce31bc'
assert digest(qemu.read_bytes()) == 'ba5348ee1995a633cfbb00cfe26742cd86aa4facb1eedae2d89f6d93f736d483'
facts = [('libdep.so', 'answer', 6, 0x114, 1, ''), ('libconsumer.so', 'slot', 4, 0x134, 2, '.')]
with tempfile.TemporaryDirectory(prefix='i386-lookup-') as tmp:
    root = Path(tmp)
    pkg = root / 'pkg'
    pkg.mkdir()
    lib = root / 'guest/lib'
    lib.mkdir(parents=True)
    shutil.copy(loader, lib/'ld-linux.so.2')
    driver = root/'Driver.lean'
    driver.write_text('import Patchelf.Main\n')
    orig = {n: gzip.decompress((here.parent/'native/unversioned'/f'{n}.gz').read_bytes())
            for n in ['app', *(row[0] for row in facts)]}
    (pkg/'app').write_bytes(orig['app'])
    (pkg/'app').chmod(0o755)
    fixed = {}

    def guest(pair, expected, missing=None):
        for n, b in pair.items():
            (pkg/n).write_bytes(b)
        env = {k: v for k, v in os.environ.items() if not k.startswith(('LD_', 'QEMU_'))}
        r = subprocess.run([qemu, '-L', lib.parent, '-E', 'LD_DEBUG=bindings', './app'],
                           cwd=pkg, env=env, capture_output=True, text=True)
        assert r.returncode == expected, r.stderr
        if missing:
            assert f'undefined symbol: {missing}' in r.stderr, r.stderr
        else:
            for wanted in ["./libconsumer.so [0] to ./libdep.so [0]: normal symbol `answer'",
                           "./app [0] to ./libconsumer.so [0]: normal symbol `slot'"]:
                assert wanted in r.stderr, r.stderr
        return r.returncode

    def inspect(src, out, query, n):
        r = subprocess.run([lean, '-DwarningAsError=true', '--run', here/'Export.lean',
                            src, out, query, str(n)], check=True, capture_output=True, text=True)
        assert 'imports-equal=true stage-pools=true final-pools=true' in r.stdout
        assert r.stdout.count(f'name={query} ') == 6
        return r.stdout

    logs = {'original': guest({n:orig[n] for n, *_ in facts}, 42)}
    for n, q, size, table, ordinal, path in facts:
        src, out = root/n, root/(n+'.out')
        src.write_bytes(orig[n])
        subprocess.run([lean, '--run', driver, '--set-os-abi', 'linux', '--set-rpath',
                        path, '--output', out, src], check=True)
        fixed[n] = out.read_bytes()
        assert fixed[n][7] == 3 and [i for i,(a,b) in enumerate(zip(orig[n], fixed[n], strict=True)) if a!=b] == [7]
        logs[n] = inspect(src,out,q,size)
    logs['normal'] = guest(fixed,42)
    for n, q, size, table, ordinal, path in facts:
        for value in ([2,3] if q=='answer' else [2]):
            b = bytearray(fixed[n])
            index = table + ordinal*16 + 13
            assert b[index]==0
            b[index]=value
            out = root/'visibility'
            out.write_bytes(b)
            snapshot = inspect(root/n,out,q,size)
            assert snapshot.count(f'other={value} ') == 2
            logs[f'{q}.{value}'] = guest({**fixed,n:b},127 if value==2 else 42,q if value==2 else None)
    # Original RUNPATH and st_name now both point to "slot". A fitting request
    # lacking a compatible stored index is rejected by the actual setter.
    b = bytearray(orig['libconsumer.so'])
    assert int.from_bytes(b[0x1d0:0x1d4],'little')==29 and b[0x1a1:0x1a6]==b'slot\0'
    b[0x1d4:0x1d8]=(1).to_bytes(4,'little')
    src,out=root/'shared.so',root/'unpublished'
    src.write_bytes(b)
    r=subprocess.run([lean,'--run',driver,'--set-os-abi','linux','--set-rpath','xx','--output',out,src],capture_output=True,text=True)
    assert r.returncode!=0 and not out.exists() and 'shared or too short' in r.stderr
    logs['shared-name-refusal']=r.stderr.strip()
    print(json.dumps(logs,indent=2))
