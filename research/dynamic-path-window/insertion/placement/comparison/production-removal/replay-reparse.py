"""Replay the changed-byte removal stages and final validator on installed AArch64 programs."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
import tempfile
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--patchelf', required=True, type=Path)
    p.add_argument('--sdk', required=True, type=Path)
    p.add_argument('--project', required=True, type=Path)
    p.add_argument('programs', nargs='+', type=Path, help='Installed ELF64 LE AArch64 programs with --version')
    a = p.parse_args()
    tool = a.patchelf.resolve()
    lean = a.sdk.resolve() / 'bin/lean'
    project = a.project.resolve()
    env = {k: v for k, v in os.environ.items() if not k.startswith('LD_')}
    env['LEAN_PATH'] = os.pathsep.join(str(project / s) for s in (
        '.lake/build/lib/lean', '.lake/packages/Cli/.lake/build/lib/lean'))

    def run(cmd, expected=0):
        r = subprocess.run(cmd, env=env, capture_output=True)
        if r.returncode != expected:
            raise ValueError(f'{cmd[0]} exited {r.returncode}: {r.stderr.decode()}')
        return r

    record = {'production': digest(tool.read_bytes()), 'programs': []}
    path = '$ORIGIN/lib-reparse'
    observer = Path(__file__).resolve().with_name('ObservePublication.lean')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for case, original in enumerate(a.programs):
            before = original.read_bytes()
            if before[:6] != bytes.fromhex('7f454c460201') or struct.unpack_from('<H', before, 18)[0] != 183:
                raise ValueError('requires native ELF64 little-endian AArch64')
            src = work / f'src-{case}'
            run([tool, '--force-rpath', '--set-rpath', path, '--output', src, original])
            data = src.read_bytes()
            old_native = run([src, '--version']).stdout
            results = {}
            for corrupt in ([False, True] if case == 0 else [False]):
                name = 'incongruent-load' if corrupt else 'ordinary'
                inp = src
                change = None
                if corrupt:
                    buf = bytearray(data)
                    phoff, = struct.unpack_from('<Q', buf, 32)
                    stride, count = struct.unpack_from('<HH', buf, 54)
                    for i in range(count):
                        pos = phoff + i*stride
                        t, _, off, vaddr, _, _, _, align = struct.unpack_from('<II6Q', buf, pos)
                        if t == 1 and align > 1 and off % align == vaddr % align and off % (2*align) != vaddr % (2*align):
                            struct.pack_into('<Q', buf, pos+48, 2*align)
                            change = {'program_index': i, 'field_offset': pos+48, 'old_align': align, 'new_align': 2*align}
                            break
                    if not change:
                        raise ValueError('first program must have a suitable LOAD for the congruence control')
                    inp = work / 'incongruent'
                    inp.write_bytes(buf)
                input_hash = digest(inp.read_bytes())
                seen = run([lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000', '--run', observer, inp]).stdout.decode()
                assert 'body equals input true; cache absent true' in seen
                assert 'true/true/true; named pool separation true; elected program reads 0' in seen
                assert 'flagStep unchanged from compaction true; full flag bytes agree true; trailer restoration identity true' in seen
                dest = work / f'out-{case}-{name}'
                r = run([tool, '--remove-rpath', '--output', dest, inp], 1 if corrupt else 0)
                entry = {'input': input_hash, 'observations': seen.splitlines(), 'status': r.returncode, 'stderr': r.stderr.decode()}
                if corrupt:
                    assert not dest.exists() and 'PT_LOAD offset/vaddr congruence failed' in entry['stderr']
                    assert 'final validation refused' in seen
                    entry['mutation'] = change
                else:
                    assert 'final validation ok' in seen
                    after = run([dest, '--version']).stdout
                    assert old_native == after
                    entry.update(output=digest(dest.read_bytes()), version_stdout=digest(after))
                assert input_hash == digest(inp.read_bytes())
                results[name] = entry
            assert before == original.read_bytes()
            record['programs'].append({'installed': str(original), 'sha256': digest(before), 'RPATH': path, 'cases': results})
    print(json.dumps(record, indent=2))


if __name__ == '__main__':
    main()
