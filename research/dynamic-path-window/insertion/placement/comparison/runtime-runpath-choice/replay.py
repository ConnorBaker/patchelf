"""Replay the actual Lean reader and setter on three pinned Debian AArch64 files."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
for arg in ["lake", "mathlib", "imports", "bin", "output"]:
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
sha = lambda data: hashlib.sha256(data).hexdigest()
sources = {
    "apt": "83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01",
    "bluetooth-sendto": "3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124",
    "true": "a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88",
}
cases = [
    ("apt", "$ORIGIN/lib", "fresh", "a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886"),
    ("bluetooth-sendto", "$ORIGIN/../lib", "stored", "c37bcbb81efaa4d294218c6e4ab9db6ccf99909f14ee964f60e47e09c97db382"),
    ("apt", "libc.so.6", "stored", "1b8bd6dd0910e630c355ab5125dbda987917decc40e411be2e36c0d2a211f1bf"),
    ("true", "$ORIGIN/lib", None, None),
]
main = Path(__file__).resolve().with_name("RunpathChoiceMain.lean")
args.output.mkdir(exist_ok=True, parents=True)
work = Path(tempfile.mkdtemp(dir=args.output.resolve()))
env = {k: v for k, v in os.environ.items() if k in ["HOME", "PATH", "ELAN_HOME", "LANG", "LC_ALL", "TMPDIR"]}
env["LEAN_PATH"] = str(args.imports.resolve())


def run(*argv):
    command = [str(args.lake.resolve()), "env", "lean", "-DmaxHeartbeats=200000", "--run", str(main), *map(str, argv)]
    r = subprocess.run(command, cwd=args.mathlib.resolve(), env=env, capture_output=True, text=True, timeout=180)
    assert "warning:" not in r.stdout + r.stderr
    return r


def observe(file):
    r = run("read", file)
    assert r.returncode == 0, r.stderr
    return ast.literal_eval(r.stdout)


results = []
for i, (name, text, policy, expected) in enumerate(cases):
    src = (args.bin / name).resolve()
    assert sha(src.read_bytes()) == sources[name]
    dest = work / f"{i}.elf"
    dest.write_bytes(b"sentinel")
    old_paths, old_refs = observe(src)
    assert old_paths == []
    r = run("set", src, dest, text)
    assert sha(src.read_bytes()) == sources[name]
    record = dict(file=name, input_sha256=sources[name], request=text, exit=r.returncode, policy=policy)
    if policy is None:
        assert r.returncode != 0 and dest.read_bytes() == b"sentinel", r
        record["reason"] = r.stderr.strip()
        assert record["reason"] == "uncaught exception: source outside new-text runtime profile"
    else:
        assert r.returncode == 0 and r.stdout.strip().endswith("." + policy), r
        actual = sha(dest.read_bytes())
        assert expected is None or actual == expected, (actual, expected)
        new_paths, new_refs = observe(dest)
        assert new_paths == [(29, list(text.encode()))] and old_refs == new_refs
        record.update(output_sha256=actual, old_retained=old_refs, target_paths=new_paths)
    results.append(record)
receipt = {"cases": results, "main_sha256": sha(main.read_bytes())}
(work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(work / "receipt.json")
