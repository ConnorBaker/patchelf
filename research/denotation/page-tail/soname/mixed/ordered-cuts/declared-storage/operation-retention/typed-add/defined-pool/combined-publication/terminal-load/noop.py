"""Observe unchanged requests and failed writes on paired public Main commands."""

from pathlib import Path
import hashlib, json, os, subprocess, sys

p, w = map(lambda x: Path(x).resolve(), sys.argv[1:])
cases = w / "same"
cases.mkdir()
result = {}


def sha(b):
    return hashlib.sha256(b).hexdigest()


for label, origin, trailer in [
    (i, p / "commands" / (i + "-src"), b"") for i in ["12", "36", "37", "40"]
] + [
    (tag, p / "first/61-cli-program-roles/source", tail)
    for tag, tail in [("ordinary", b""), ("trailer", b"\0PKG-UNOWNED-TRAILER\xff")]
]:
    src = cases / (label + "-source")
    raw = origin.read_bytes() + trailer
    src.write_bytes(raw)
    sourceTime = src.stat().st_mtime_ns
    row = {}
    for name, tier in [("before", p), ("joined", w)]:
        tool = tier / "vm-case"
        env = dict(os.environ, LEAN_PATH=str(tier / "lib"))
        q = subprocess.run(
            [tool, "--print-rpath", src], env=env, check=True, capture_output=True
        )
        assert q.stdout.endswith(b"\n")
        calls = [
            ("same", ["--set-rpath", os.fsdecode(q.stdout[:-1])]),
            ("same-debug", ["--debug", "--set-rpath", os.fsdecode(q.stdout[:-1])]),
        ]
        if label == "trailer":
            calls.append(("held-edit", ["--set-rpath", "/x"]))
        rows = {}
        for k, args in calls:
            dest = cases / (label + "-" + name + k)
            dest.write_bytes(b"SENT")
            mtime = dest.stat().st_mtime_ns
            run = subprocess.run(
                [tool, *args, "--output", dest, src], env=env, capture_output=True
            )
            published = dest.read_bytes()
            sentinel = published == b"SENT"
            assert src.read_bytes() == raw and src.stat().st_mtime_ns == sourceTime
            assert not run.returncode or (sentinel and dest.stat().st_mtime_ns == mtime)
            stdout = run.stdout.decode(errors="replace")
            stderr = run.stderr.decode(errors="replace")
            for path, marker in [(src, "<input>"), (dest, "<output>")]:
                stdout = stdout.replace(str(path), marker)
                stderr = stderr.replace(str(path), marker)
            rows[k] = dict(
                exit=run.returncode,
                stdout=stdout,
                stderr=stderr,
                source=sha(raw),
                requestHex=q.stdout[:-1].hex(),
                output=sha(published),
                unchangedBytes=published == raw,
                sentinel=sentinel,
                trailerRetained=(not sentinel and published.endswith(trailer))
                if trailer
                else None,
            )
        row[name] = rows
    result[label] = row
    assert row["before"] == row["joined"], (label, row)
(w / "noops.json").write_text(json.dumps(result, indent=2))
