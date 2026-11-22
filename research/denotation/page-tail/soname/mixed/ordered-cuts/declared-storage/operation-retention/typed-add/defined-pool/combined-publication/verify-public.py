from pathlib import Path
import json, sys, os, gzip, tarfile, hashlib, subprocess, struct

d, r, f, s = map(lambda p: Path(p).resolve(), sys.argv[1:])
env = dict(os.environ, LEAN_PATH=str(d / "lib"))
w = d / "commands"
w.mkdir(exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
expected = json.load(gzip.open(r / "results.json.gz"))
pinned = json.loads((f / "bindings.json").read_bytes())
rec = {}
for i in ["12", "36", "37", "40"]:
    inp = w / (i + "-src")
    out = w / (i + "-dest")
    inp.write_bytes(tarfile.open(r / "subjects.tar.xz").extractfile(i + "/src").read())
    out.write_bytes(b"sentinel")
    a = subprocess.run(
        [
            s / "lean",
            "--run",
            d / "MainOnly.lean",
            "--force-rpath",
            "--set-rpath",
            "$ORIGIN/../lib",
            "--output",
            out,
            inp,
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    b = subprocess.check_output(
        [s / "lean", "--run", r / "Read.lean", inp, out], env=env, text=True
    ).strip()
    h = sha(out.read_bytes())
    obs = dict(line.split("=", 1) for line in b.splitlines())
    assert (
        a.returncode == 0
        and h == expected["exactFiles"][i + "/candidate"]
        and obs == expected["read"][i]["masked"]
    ), (i, h, obs)
    rec[i] = dict(sha=h, observations=obs)
    print(i, h, flush=True)
(d / "installed.json").write_text(json.dumps(rec, indent=2))
sys.path.insert(0, str(f))
import replay

os.environ["LEAN_PATH"] = str(d / "lib")
full = replay.run(d / "vm-case", w)
prior = json.load(gzip.open(f / "results.json.gz"))["reached"]
actual = json.loads(json.dumps(full))
diff = []
for case, rows in actual.items():
    for key, v in rows.items():
        if v != prior[case][key]:
            diff.append((case, key, v, prior[case][key]))
meta = dict(equal=not diff, diff=diff, full=full)
orig = bytearray(gzip.decompress(replay.SOURCE.read_bytes()))
struct.pack_into("<Q", orig, 65016, 126)
src = w / "double"
src.write_bytes(orig)
dest = w / "raw"
text = subprocess.check_output(
    [s / "lean", "--run", f / "Final.lean", src, dest], env=env, text=True
)
assert text.splitlines() == pinned["endpoints"] and src.read_bytes() == orig
data = dest.read_bytes()
refs = replay.rows(data)
pool = replay.layout(data)[2]
assert [(t, pool[v : v + 5]) for t, _, v, _ in refs if t in (15, 29)] == [
    (29, b"/s\0t\0"),
    (15, b"/earl"),
]
meta.update(
    countedSha=sha(data),
    countedSame=sha(data) == pinned["countedSha"],
    endpoints=text.splitlines(),
)
(d / "residual.json").write_text(json.dumps(meta, indent=2))
print("residual", len(diff), meta["countedSame"])
