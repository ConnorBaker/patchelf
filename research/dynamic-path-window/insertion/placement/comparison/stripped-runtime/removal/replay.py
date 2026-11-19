"""Exercise the built command; independently read the active ELF64 dynamic rows and pool."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read(data):
    assert data[:5] == b'\x7fELF\x02'
    fmt = {1: '<', 2: '>'}[data[5]]
    def values(spec, off):
        return struct.unpack_from(fmt + spec, data, off)
    phoff, = values('Q', 32)
    stride, count = values('HH', 54)
    ph = [values('IIQQQQQQ', phoff + i*stride) for i in range(count)]
    [dynamic] = [p for p in ph if p[0] == 2]
    rows = []
    for off in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        tag, value = values('QQ', off)
        if tag == 0:
            break
        rows.append((tag, value))
    else:
        raise ValueError('unterminated DYNAMIC')
    [address] = [v for t, v in rows if t == 5]
    [size] = [v for t, v in rows if t == 10]
    [base] = [p[2]+address-p[3] for p in ph if p[0] == 1 and p[3] <= address and address+size <= p[3]+p[5]]
    pool = data[base:base+size]
    return rows, off, value, pool, base

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--runner', required=True, type=Path)
parser.add_argument('--out', required=True, type=Path)
parser.add_argument('--refuse', required=True, type=Path)
parser.add_argument('inputs', nargs='+', type=Path)
args = parser.parse_args()
args.out.mkdir(parents=True, exist_ok=False)
runner = args.runner.resolve()
results = []
for i, src in enumerate(args.inputs):
    old = src.read_bytes()
    rows, stop, _, pool, base = read(old)
    tag, idx = rows[-1]
    assert tag in (15, 29) and all(t not in (15,29) for t,v in rows[:-1])
    text = pool[idx:pool.index(b'\0',idx)].decode()
    pos = stop-16
    dst = args.out / f'{i}.elf'
    subprocess.run([runner, src, dst], check=True)
    result = dst.read_bytes()
    assert result == old[:pos] + bytes(8) + old[pos+8:]
    after, new_stop, residual, new_pool, new_base = read(result)
    assert (after, new_stop, residual, new_pool, new_base) == (rows[:-1], pos, idx, pool, base)
    results.append(dict(source=src.name, input_sha256=digest(old), output_sha256=digest(result), path_tag=tag,
                        path=text, tag_offset=pos, residual=residual, pool_offset=base, size=len(old),
                        actual_changed_offsets=[j for j in range(pos,pos+8) if old[j] != result[j]],
                        retained_needed=[pool[v:pool.index(b'\0',v)].decode() for t,v in after if t==1],
                        source_sha_unchanged=(digest(src.read_bytes())==digest(old)), obsolete_path_bytes_retained=True))
for existing in (False,True):
    rejected = args.out / ('existing' if existing else 'missing')
    if existing:
        rejected.write_bytes(b'KEEP')
    trial = subprocess.run([runner,args.refuse,rejected],capture_output=True)
    assert trial.returncode and b'expected one trailing RPATH or RUNPATH' in trial.stderr+trial.stdout
    assert (rejected.read_bytes()==b'KEEP') if existing else (not rejected.exists())
print(json.dumps(dict(accepted=results,refusal_source_sha256=digest(args.refuse.read_bytes()),
                      refusal_missing_stays_missing=True,refusal_existing_preserved=True),indent=2))
