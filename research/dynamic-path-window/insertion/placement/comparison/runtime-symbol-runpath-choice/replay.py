"""Compare the public Lean read command on each source and its actual emitted bytes."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for name in ["lake", "mathlib", "imports", "bin", "output"]:
    p.add_argument("--" + name, required=True, type=Path)
a = p.parse_args()
cli = Path(__file__).resolve().with_name("SymbolRunpathMain.lean")
a.output.mkdir(parents=True, exist_ok=True)
work = Path(tempfile.mkdtemp(prefix="symbols ", dir=a.output.resolve()))
env = {k: v for k, v in os.environ.items() if k in ("HOME", "PATH", "ELAN_HOME", "LANG", "LC_ALL", "TMPDIR")}
env["LEAN_PATH"] = str(a.imports.resolve())
sha = lambda b: hashlib.sha256(b).hexdigest()


def invoke(*argv):
    cmd = [str(a.lake.resolve()), "env", "lean", "-DmaxHeartbeats=200000", "--run", str(cli), *map(str, argv)]
    r = subprocess.run(cmd, cwd=a.mathlib.resolve(), env=env, text=True, capture_output=True, timeout=180)
    assert "warning:" not in r.stdout + r.stderr
    return r


def read(path):
    r = invoke("read", path)
    assert r.returncode == 0, r.stderr
    return ast.literal_eval(r.stdout.replace("true", "True").replace("false", "False"))


apt, bluetooth = [(a.bin / name).resolve() for name in ("apt", "bluetooth-sendto")]
b = apt.read_bytes()
assert sha(b) == "83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01"
assert sha(bluetooth.read_bytes()) == "3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124"
assert int.from_bytes(b[768:772], "little") == 56
aliases = {}
for index in (1691, 1693):
    aliases[index] = work / f"apt symbol3 index {index}.elf"
    aliases[index].write_bytes(b[:768] + index.to_bytes(4, "little") + b[772:])

overlap = "uncaught exception: fresh RUNPATH writes overlap symbol observation"
cases = [
    (apt, "set", "$ORIGIN/lib", "fresh", "a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886"),
    (bluetooth, "set", "$ORIGIN/../lib", "stored", "c37bcbb81efaa4d294218c6e4ab9db6ccf99909f14ee964f60e47e09c97db382"),
    (apt, "set", "libc.so.6", "stored", "1b8bd6dd0910e630c355ab5125dbda987917decc40e411be2e36c0d2a211f1bf"),
    (apt, "fresh", "libc.so.6", "fresh", "b70d711102afbff89897fc82571673aee3325df14aa8d41d0835f4850f828f56"),
    (aliases[1691], "set", "$ORIGIN/lib", None, overlap),
    (aliases[1693], "set", "libc.so.6", "stored", None),
    (aliases[1693], "fresh", "libc.so.6", None, overlap),
]
origins, results = {}, []
for i, (src, op, request, selected, expected) in enumerate(cases):
    before = src.read_bytes()
    if src not in origins:
        origins[src] = read(src)
    paths, retained, names = origins[src]
    assert paths == [] and names[0] == (False, [])
    if src in aliases.values():
        assert names[3] == (True, [])
    out = work / f"target {i}.elf"
    out.write_bytes(b"sentinel")
    r = invoke(op, src, out, request)
    assert src.read_bytes() == before
    row = dict(source=src.name, src_sha256=sha(before), command=op, request=request, exit=r.returncode,
               symbols=len(names), ordinal3=names[3], retained=len(retained))
    if selected is None:
        assert r.returncode and r.stderr.strip() == expected and out.read_bytes() == b"sentinel", r
        row["error"] = r.stderr.strip()
    else:
        assert r.returncode == 0 and r.stdout.strip().endswith("." + selected), r
        out_hash = sha(out.read_bytes())
        assert expected is None or out_hash == expected, out_hash
        assert read(out) == ([(29, list(request.encode()))], retained, names)
        row.update(policy=selected, dst_sha256=out_hash)
    results.append(row)
receipt = work / "receipt.json"
receipt.write_text(json.dumps(dict(cli_sha256=sha(cli.read_bytes()), cases=results), indent=2) + "\n")
print(receipt)
