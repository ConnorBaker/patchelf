from pathlib import Path
import sys, subprocess, struct, hashlib, json, os
if len(sys.argv) != 6:
    raise SystemExit("usage: printed.py AARCH64_TRUE PREVIOUS_CLI SELECTED_CLI REFERENCE_CLI NEW_DIRECTORY")
seed, prior, now, reference, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=False)
u = struct.unpack_from
b = seed.read_bytes()
sh = u('<Q', b, 40)[0]
ent, n, ni = u('<HHH', b, 58)
secs = [u('<IIQQQQIIQQ', b, sh + ent * j) for j in range(n)]
s = secs[ni]
st = b[s[4]:s[4] + s[5]]
names = {st[a[0]:].split(b'\x00')[0].decode(): j for j, a in enumerate(secs)}
dy = names['.dynamic']
dn = secs[dy]
ss = secs[dn[6]]
assert dn[6] == names['.dynstr']
orig = b[ss[4]:ss[4] + ss[5]]
off, = [u('<Q', b, x + 8)[0] for x in range(dn[4], dn[4] + dn[5], 16) if u('<Q', b, x)[0] == 1 and orig[u('<Q', b, x + 8)[0]:].startswith(b'libc.so.6\x00')]
assert orig[off:off + 10] == b'libc.so.6\x00'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def mutate(name, delta=0, nobits=False, badlink=False):
    raw = bytearray(b)
    pool = (len(raw) + 7) // 8 * 8
    raw.extend(bytes(pool - len(raw)))
    clone = bytearray(orig)
    clone[off:off + 9] = b'libx.\xffo.7'
    raw.extend(clone)
    table = (len(raw) + 7) // 8 * 8 + delta
    raw.extend(bytes(table - len(raw)))
    raw.extend(b[dn[4]:dn[4] + dn[5]])
    struct.pack_into('<Q', raw, sh + dn[6] * ent + 24, pool)
    struct.pack_into('<Q', raw, sh + dy * ent + 24, table)
    if nobits:
        struct.pack_into('<I', raw, sh + dy * ent + 4, 8)
    if badlink:
        struct.pack_into('<I', raw, sh + dy * ent + 40, 0)
    f = out / name
    f.write_bytes(raw)
    return f
fs = {'ordinary': seed, 'split-aligned': mutate('aligned'), 'split-unaligned': mutate('unaligned', 1), 'split-no-bits': mutate('no-bits', 1, True), 'bad-link': mutate('bad-link', badlink=True)}
cases = {'print': ['--print-needed'], 'path-print': ['--set-rpath', '/example', '--print-needed'], 'print-path': ['--print-needed', '--set-rpath', '/example'], 'rename-print': ['--replace-needed', 'libc.so.6', 'libc.so.5', '--print-needed'], 'path-only': ['--set-rpath', '/example']}
res = {}
for fid, f in fs.items():
    res[fid] = {}
    for ver, exe in [('previous', prior), ('selected', now), ('cpp', reference)]:
        for action, args in cases.items():
            dest = out / f'{fid}-{ver}-{action}.out'
            before = sha(f)
            cmd = [str(exe), *args, '--output', str(dest), str(f)] if action != 'print' else [str(exe), *args, str(f)]
            r = subprocess.run(cmd, capture_output=True, timeout=20)
            assert sha(f) == before
            rec = {'exit': r.returncode, 'stdout_hex': r.stdout.hex(), 'stderr': r.stderr.decode(errors='replace'), 'out': sha(dest) if dest.exists() else None}
            if dest.exists() and r.returncode == 0:
                reread = subprocess.run([exe, '--print-needed', dest], capture_output=True, timeout=20)
                rec['reread'] = [reread.returncode, reread.stdout.hex()]
            res[fid][ver + '/' + action] = rec
def read_result(fixture, actor, action="print"):
    value = res[fixture][actor + "/" + action]
    return value["exit"], bytes.fromhex(value["stdout_hex"])

ordinary_names = b"libc.so.6\nld-linux-aarch64.so.1\n"
section_names = ordinary_names.replace(b"libc.so.6", b"libx.\xffo.7")
for actor in ("previous", "selected", "cpp"):
    assert read_result("ordinary", actor) == (0, ordinary_names)
    assert read_result("split-aligned", actor) == (0, section_names)
assert read_result("split-unaligned", "previous") == (0, section_names)
for actor in ("selected", "cpp"):
    assert read_result("split-unaligned", actor) == (1, b"")
assert read_result("split-no-bits", "selected") == (0, b"")
assert read_result("split-no-bits", "cpp") == (1, b"")
assert read_result("bad-link", "selected") == (1, b"")
assert read_result("bad-link", "cpp") == (0, section_names)
for action in ("path-print", "print-path"):
    assert read_result("split-aligned", "cpp", action) == (0, section_names)
    assert read_result("split-aligned", "selected", action) == (1, b"")
assert read_result("split-aligned", "selected", "rename-print") == (1, section_names)
assert read_result("split-aligned", "cpp", "rename-print") == (0, section_names)
(out / 'report.json').write_text(json.dumps({'inputs': {k: sha(v) for k, v in fs.items()}, 'binaries': {k: sha(x) for k, x in [('previous', prior), ('selected', now), ('cpp', reference)]}, 'observations': res}, indent=2) + '\n')
