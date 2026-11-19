"""Compare the three actual removers on the generated provider-choice fixture."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
import tempfile
from pathlib import Path

PATHS = {15, 29}
REL = 0x70000035
STRINGS = {1, 14, 15, 29}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def observe(data, split=False):
    assert data[:7] == b'\x7fELF\x02\x01\x01'
    phoff, shoff = struct.unpack_from('<QQ', data, 32)
    stride, count, shstride, shcount = struct.unpack_from('<4H', data, 54)
    ph = [struct.unpack_from('<II6Q', data, phoff + i * stride) for i in range(count)]
    sh = [struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shstride) for i in range(shcount)]
    dyn, = [p for p in ph if p[0] == 2]
    dsec, = [s for s in sh if s[1] == 6]
    assert (dsec[4] != dyn[2]) == split and not any(s[1] == 2 for s in sh)
    rows = []
    for i in range(dyn[5] // 16):
        tag, val = struct.unpack_from('<QQ', data, dyn[2] + i * 16)
        if tag == 0:
            break
        rows.append((tag, val))
    else:
        raise ValueError('unterminated runtime DYNAMIC')
    addr, = [v for t, v in rows if t == 5]
    size, = [v for t, v in rows if t == 10]
    owner, = [p for p in ph if p[0] == 1 and p[3] <= addr and addr+size <= p[3]+p[5]]
    off = owner[2] + addr - owner[3]
    pool = data[off:off+size]
    assert sh[dsec[6]][4:6] == (off, size)
    meaning = [(t, pool[v:pool.index(0, v)].hex() if t in STRINGS else v) for t, v in rows]
    return dyn[2], rows, val, pool, meaning


def run(command, env, cwd=None):
    return subprocess.run(command, cwd=cwd, env=env, capture_output=True, check=False)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ['fixture', 'production', 'upstream', 'formal']:
        p.add_argument('--'+k, type=Path, required=True)
    p.add_argument('--keep-split', type=Path,
                   help='Create a new copy of the split-selector input for source-reader comparisons.')
    a = p.parse_args()
    base = a.fixture / 'with-rpath'
    source = base.read_bytes()
    off, rows, _, _, _ = observe(source)
    last = len(rows)-1
    assert rows[last][0] == 15
    dbg, = [i for i,(t,v) in enumerate(rows) if t == 21]
    env = dict(os.environ)
    for k in ('LD_PRELOAD', 'LD_AUDIT', 'LD_LIBRARY_PATH'):
        env.pop(k, None)
    cases = []
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        for name in ['first', 'second']:
            (work/name).symlink_to((a.fixture/name).resolve(), target_is_directory=True)
        runtime = {**env, 'LD_LIBRARY_PATH': str(work/'second')}
        for name in ['trailing', 'duplicate-rpath', 'interior-rpath', 'relative-tag', 'split-selector']:
            data = bytearray(source)
            if name not in ['trailing', 'split-selector']:
                struct.pack_into('<QQ', data, off+16*dbg, *rows[last])
            if name in ['interior-rpath', 'relative-tag']:
                struct.pack_into('<QQ', data, off+16*last,
                                 REL if name == 'relative-tag' else 21,
                                 0x1234 if name == 'relative-tag' else 0)
            split = name == 'split-selector'
            if split:
                shoff, = struct.unpack_from('<Q', data, 40)
                stride, count = struct.unpack_from('<HH', data, 58)
                hdr, = [h for h in range(shoff, shoff+stride*count, stride)
                        if struct.unpack_from('<I', data, h+4)[0] == 6]
                pos, length = struct.unpack_from('<QQ', data, hdr+24)
                assert pos == off
                copy = data[pos:pos+length]
                struct.pack_into('<QQ', copy, last*16, 21, 0)
                struct.pack_into('<Q', data, hdr+24, len(data))
                data.extend(copy)
                if a.keep_split:
                    with a.keep_split.open('xb') as saved:
                        saved.write(data)
            inp = work/name
            inp.write_bytes(data)
            inp.chmod(0o755)
            _, old, residual, oldpool, oldmeaning = observe(data, split)
            oldnative = run([inp], runtime)
            assert oldnative.returncode == 0 and oldnative.stdout == b'choice=11\n'
            record = dict(name=name, input_sha256=sha(data), active_count=len(old),
                          source_terminator_value=residual, before_choice=11, outcomes={})
            for tool in ['production', 'upstream', 'formal']:
                out = work/(name+'-'+tool)
                if tool == 'formal':
                    r = run([a.formal, inp, out], env)
                else:
                    r = run([getattr(a, tool),'--remove-rpath','--output',out,inp], env)
                o = dict(status=r.returncode, stderr=r.stderr.decode())
                record['outcomes'][tool] = o
                if name != 'trailing' and tool == 'formal':
                    reason = ('incompatible source DYNAMIC starts or terminated capacities' if split else
                              'expected one trailing RPATH or RUNPATH')
                    assert r.returncode != 0 and reason in o['stderr'] and not out.exists()
                    continue
                assert r.returncode == 0 and out.exists()
                out.chmod(0o755)
                result = out.read_bytes()
                newoff, new, residual, newpool, meaning = observe(result, split)
                expected = [(t,v) for t,v in old if t not in PATHS]
                if split:
                    assert result == data
                    expected = old
                if name == 'relative-tag':
                    o['moved_relative_value'] = [old[-1][1], new[-1][1]]
                    assert new[-1] == (REL, 0x1234+16)
                    expected[-1] = new[-1]
                assert off == newoff and expected == new and newpool == oldpool
                if name not in ['relative-tag', 'split-selector']:
                    assert meaning == [row for row in oldmeaning if row[0] not in PATHS]
                assert len(result) == len(data)
                got = run([out], runtime)
                choice = 11 if split else 22
                assert got.returncode == 0 and got.stdout == f'choice={choice}\n'.encode()
                o.update(sha256=sha(result), terminator_value=residual, after_choice=choice,
                         row_count=len(new), retained_pool_sha256=sha(newpool),
                         differences=[[i,x,y] for i,(x,y) in enumerate(zip(data,result)) if x!=y])
            assert record['outcomes']['production']['sha256'] == record['outcomes']['upstream']['sha256']
            cases.append(record)
    print(json.dumps({'production_sha256':sha(a.production.read_bytes()),
                      'upstream_sha256':sha(a.upstream.read_bytes()),
                      'formal_runner_sha256':sha(a.formal.read_bytes()),
                      'cases':cases}, indent=2))


if __name__ == '__main__':
    main()
