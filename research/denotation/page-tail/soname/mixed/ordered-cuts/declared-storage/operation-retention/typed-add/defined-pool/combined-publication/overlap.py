from pathlib import Path
import subprocess as sp, struct, json, os, sys, hashlib, tarfile

d, r, sdk = map(lambda x: Path(x).resolve(), sys.argv[1:])
w = d / "hostile"
w.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(d / "lib"))
h = lambda b: hashlib.sha256(b).hexdigest()
base = w / "ffi"
base.write_bytes(tarfile.open(r / "subjects.tar.xz").extractfile("36/src").read())


def run(args):
    p = sp.run(args, env=env, capture_output=True, text=True)
    return dict(
        exit=p.returncode,
        stdout=p.stdout.strip().replace(str(w), "$WORK"),
        stderr=p.stderr.strip().replace(str(w), "$WORK"),
    )


def edit(src, name, request):
    out = w / name
    out.write_bytes(b"SENT")
    q = run(
        [
            sdk / "lean",
            "--run",
            d / "MainOnly.lean",
            "--force-rpath",
            "--set-rpath",
            request,
            "--output",
            out,
            src,
        ]
    )
    q.update(sha=h(out.read_bytes()), sentinel=out.read_bytes() == b"SENT")
    return out, q


def geom(b):
    sh = struct.unpack_from("<Q", b, 40)[0]
    num = struct.unpack_from("<H", b, 60)[0]
    rows = [struct.unpack_from("<IIQQQQIIQQ", b, sh + i * 64) for i in range(num)]
    dyn = next(a for a in rows if a[1] == 6)
    pool = rows[dyn[6]]
    ver = next(a for a in rows if a[1] == 0x6FFFFFFD)
    p0 = struct.unpack_from("<Q", b, 32)[0]
    n = struct.unpack_from("<H", b, 56)[0]
    return (
        dyn,
        pool,
        ver,
        [(p, struct.unpack_from("<II6Q", b, p)) for p in range(p0, p0 + n * 56, 56)],
    )


seed, rc = edit(base, "seed", "Q" * 128)
assert rc["exit"] == 0, rc
b = bytearray(seed.read_bytes())
dyn, pool, v, ph = geom(b)
strings = bytes(b[pool[4] : pool[4] + pool[5]])
word = b"LIBFFI_BASE_8.0\0"
start = (pool[4] + strings.index(b"Q" * 128) + 3) // 4 * 4
note = struct.pack("<III", 4, len(word), 0x123) + b"PKG\0" + word
assert len(note) == 32
b[start : start + len(note)] = note
new = start + 16 - pool[4]
old = strings.index(word)
p = v[4]
change = 0
while True:
    n, aux, nxt = struct.unpack_from("<HxxxxII", b, p + 6)
    a = p + aux
    for j in range(n):
        val, skip = struct.unpack_from("<II", b, a)
        if val == old:
            struct.pack_into("<I", b, a, new)
            change += 1
        a += skip
    if nxt == 0:
        break
    p += nxt
assert change
ix = next(
    i
    for i in range(dyn[4], dyn[4] + dyn[5], 16)
    if struct.unpack_from("<Q", b, i)[0] in (15, 29)
)
ixstr = strings.index(b"ffi_call\0")
struct.pack_into("<Q", b, ix + 8, ixstr)
unused = next(k for k, row in ph if row[0] == 0x6474E550)
va = pool[3] + (start - pool[4])
result = {
    "seed": rc,
    "verdauxEntriesMovedToDescriptor": change,
    "descFile": start + 16,
    "descVA": va + 16,
    "cases": {},
}
for label, mode in [("note", 4), ("os", 0x60012345), ("no-claim", None)]:
    z = bytearray(b)
    if mode:
        struct.pack_into("<II6Q", z, unused, mode, 4, start, va, va, 32, 32, 4)
    src = w / label
    src.write_bytes(z)
    good = run([sdk / "lean", "--run", d / "Overlap.lean", src, src, "ffi_call"])
    damaged = bytearray(z)
    damaged[start + 16] = ord("X")
    y = w / (label + "-changed")
    y.write_bytes(damaged)
    bad = run([sdk / "lean", "--run", d / "Overlap.lean", src, y, "ffi_call"])
    out, public = edit(src, label + "-out", "$ORIGIN/../lib/" + ("real-specimen/" * 12))
    rec = dict(source=h(z), damaged=h(damaged), good=good, bad=bad, actual=public)
    if mode:
        rec["nativeBefore"] = run(
            [sys.executable, d / "native-note.py", src, str(mode)]
        )
        rec["nativeDamaged"] = run([sys.executable, d / "native-note.py", y, str(mode)])
        if public["exit"] == 0:
            rec["nativeOutput"] = run(
                [sys.executable, d / "native-note.py", out, str(mode)]
            )
    result["cases"][label] = rec
    print(label, good, bad, public, flush=True)
(d / "overlaps.json").write_text(json.dumps(result, indent=2))
