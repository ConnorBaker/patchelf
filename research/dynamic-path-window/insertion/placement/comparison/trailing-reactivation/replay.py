"""Rebuild the inverse and test the actual public removal and current-file reactivation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def replay():
    parse = argparse.ArgumentParser(description=__doc__)
    for name in ["lake", "mathlib", "imports", "remove-cli", "input", "out"]:
        parse.add_argument("--" + name, required=True, type=Path)
    parse.add_argument("--mode", choices=["rpath", "runpath"], required=True)
    parse.add_argument("--text", required=True)
    args = parse.parse_args()
    base = Path(__file__).resolve().parent
    sources = base / "sources"
    args.out.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="reactivation-", dir=args.out.resolve()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, args.imports.resolve()])))
    for key in ["LD_LIBRARY_PATH", "LD_AUDIT", "LD_PRELOAD"]:
        env.pop(key, None)

    def lean(*params):
        result = subprocess.run([args.lake.resolve(), "env", "lean", "-DmaxHeartbeats=200000", *params],
                                cwd=args.mathlib.resolve(), env=env, capture_output=True, text=True, check=True)
        if "warning:" in result.stdout + result.stderr:
            raise RuntimeError(result.stdout + result.stderr)
        return result.stdout.strip()

    build = json.loads((base / "evidence/build.json").read_text())
    for name in ["TrailingReactivation", "TrailingRestoration", "ReactivateMain"]:
        path = sources / (name + ".lean")
        assert hashlib.sha256(path.read_bytes()).hexdigest() == build["sources"][name]["source_sha256"]
        lean("-R", sources, "-o", out / (name + ".olean"), path)
    original = args.input.resolve()
    before = original.read_bytes()
    removed = out / "removed"
    restored = out / "restored"
    lean("--run", args.remove_cli.resolve(), original, removed)
    cli = sources / "ReactivateMain.lean"
    lean("--run", cli, removed, restored, args.mode, args.text)
    assert before == restored.read_bytes() == original.read_bytes()
    data = bytearray(removed.read_bytes())
    assert data[:6] == b"\x7fELF\x02\x01"

    def u(fmt, offset):
        return struct.unpack_from("<" + fmt, data, offset)[0]

    ph = next(p for p in (u("Q", 32) + i * u("H", 54) for i in range(u("H", 56))) if u("I", p) == 2)
    sh = next(p for p in (u("Q", 40) + i * u("H", 58) for i in range(u("H", 60))) if u("I", p + 4) == 6)
    start = u("Q", ph + 8)
    assert u("Q", sh + 24) == start
    count = next(i for i in range(u("Q", ph + 32) // 16) if u("Q", start + 16 * i) == 0)
    struct.pack_into("<Q", data, sh + 32, (count + 1) * 16)
    split = out / "narrow-section"
    split.write_bytes(data)
    after = out / "narrow-after"
    lean("--run", cli, split, after, args.mode, args.text)
    result = after.read_bytes()
    assert all(struct.unpack_from("<Q", result, start + i * 16)[0] for i in range(count + 1))
    assert struct.unpack_from("<Q", result, start + (count + 1) * 16)[0] == 0
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    report = {p.name: digest(p) for p in [original, removed, restored, split, after]}
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(out)


if __name__ == "__main__":
    replay()
