import gzip
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

H = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
r, d = map(Path, sys.argv[1:])
sys.path.insert(0, str(d / "base/editor/tests"))
sys.dont_write_bytecode = True
import comparison as c

base = d / "base/editor/.lake/build/bin/patchelf"
bins = {
    "original": base,
    "classifier": d / "classifier",
    "map": d / "proposed/editor/.lake/build/bin/patchelf",
    "width": d / "width/editor/.lake/build/bin/patchelf",
}
work = d / "package"
work.mkdir(exist_ok=True)
if not (work / "load").exists():
    c.libraries(work)
env = c.ENV


def run(args):
    return subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)


def spec(p):
    return {"rc": p.returncode, "out": p.stdout.decode(), "err": p.stderr.decode()}


out = {
    "base": str(subprocess.check_output(["git", "-C", r, "rev-parse", "a4d63af43"]).decode().strip()),
    "tools": {k: [H(v), v.stat().st_size] for k, v in bins.items()},
    "files": {},
    "package": {},
}
print(out["tools"], flush=True)
for src in sorted((d / "inputs").iterdir()):
    before = H(src)
    result = {}
    for k, b in bins.items():
        got = []
        for flags in [
            ["--print-needed"],
            ["--set-rpath", "$ORIGIN/../lib"],
            ["--print-rpath", "--set-rpath", "$ORIGIN/../lib"],
        ]:
            dst = d / "target"
            dst.write_bytes(b"SENTINEL")
            args = [b, *flags, *(["--output", dst] if "--set-rpath" in flags else []), src]
            p = run(args)
            got.append([spec(p), H(dst)])
        assert H(src) == before
        result[k] = got
    assert len(set(map(repr, result.values()))) == 1, (src, result)
    out["files"][src.name] = [before, result["original"]]
for k, b in bins.items():
    old = work / "original"
    dst = work / "guest.so"
    args = ["--replace-needed", c.OLD, c.NEW, "--set-rpath", str(work / "new")]
    p = run([b, *args, "--output", dst, old])
    assert p.returncode == 0, spec(p)
    live = run([work / "load", dst])
    assert live.stdout == b"29\n", spec(live)
    moved = work / "displaced"
    provider = work / "new" / c.NEW
    provider.rename(moved)
    try:
        absent = run([work / "load", dst])
        assert absent.returncode and os.fsencode(c.NEW) in absent.stderr
    finally:
        moved.rename(provider)
    out["package"][k] = [
        H(dst),
        spec(p),
        spec(live),
        spec(absent),
        spec(run([b, "--print-needed", "--print-rpath", dst])),
    ]
assert len(set(map(repr, out["package"].values()))) == 1
(d / "result.json").write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")

recorded = json.loads(gzip.decompress((Path(__file__).parent / "measurements.json.gz").read_bytes()))
assert out["tools"] == recorded["tools"], "different executable digests or sizes"
assert out["files"] == recorded["files"], "different upstream file, diagnostic or result bytes"
