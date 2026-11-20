"""Rebuild only the affected parser cone; never a production editor or full suite."""
import argparse, hashlib, json, os, re, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--sdk", type=Path, required=True)
p.add_argument("--parent", type=Path, required=True, help="immutable 744d repo/lean with built objects")
p.add_argument("--out", type=Path, required=True)
a = p.parse_args()
here = Path(__file__).resolve().parent
source = here.parents[2] / "lean"
a.out.mkdir(exist_ok=False)
objects = a.out / "imports"
objects.mkdir()
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
env = {"PATH": str(a.sdk / "bin") + ":/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(objects.resolve())}
deps, order = {}, []

def walk(m):
    if m in deps:
        return
    file = source / Path(*m.split(".")).with_suffix(".lean")
    deps[m] = [d for d in re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)",
                                   file.read_text(), re.M) if d.startswith("Patchelf.")]
    for d in deps[m]:
        walk(d)
    order.append(m)

walk("Patchelf.Elf.Validate")
fresh = {"Patchelf.Elf.ElfFile", "Patchelf.Elf.Parser", "Patchelf.Elf.Validate"}
for m in order:
    rel = Path(*m.split("."))
    target = objects / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    if m not in fresh:
        assert (source / rel.with_suffix(".lean")).read_bytes() == (a.parent / rel.with_suffix(".lean")).read_bytes()
        for ext in (".olean", ".olean.private", ".olean.server", ".ir"):
            old = a.parent / ".lake/build/lib/lean" / (str(rel) + ext)
            if old.exists():
                (objects / (str(rel) + ext)).symlink_to(old.resolve())

records = []
for m in order:
    if m not in fresh:
        continue
    rel = Path(*m.split("."))
    file = source / rel.with_suffix(".lean")
    imports = subprocess.check_output([str(a.sdk / "bin/lean"), "--deps", str(file)], env=env, text=True).splitlines()
    bindings = {str(q): sha(q) for name in imports for q in
                (Path(name), Path(name + ".private"), Path(name + ".server"), Path(name).with_suffix(".ir")) if q.exists()}
    r = subprocess.run([str(a.sdk / "bin/lean"), "-j1", "-DwarningAsError=true", "-o",
                        str(objects / rel.with_suffix(".olean")), str(file)], cwd=source,
                       env=env, capture_output=True, text=True)
    (a.out / (m + ".log")).write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (m, r.stderr, r.stdout)
    records.append({"module": m, "source": sha(file), "bindings": bindings,
                    "artifact": sha(objects / rel.with_suffix(".olean"))})

subprocess.run(["python3", str(here / "fixtures.py"), str(a.out / "fixtures")], check=True)
files = sorted((a.out / "fixtures").glob("*.o"))
r = subprocess.run([str(a.sdk / "bin/lean"), "-j1", "-DwarningAsError=true", "--run",
                    str(here / "Inspect.lean"), *map(str, files)], env=env, capture_output=True, text=True)
(a.out / "controls.log").write_text(r.stdout + r.stderr)
assert r.returncode == 0, r.stderr
lines = r.stdout.splitlines()
expected = {"0-0.o": "OK", "1-0.o": "OK", "1-1.o": "dynsymOffsetOutOfBounds", "2-1.o": "OK",
            "nonzero-first.o": "strtabMalformed", "nonzero-shstr-first.o": "strtabMalformed", "unterminated.o": "strtabMalformed"}
for i, f in enumerate(files):
    assert lines[2 * i].endswith(expected[f.name]), lines[2 * i]
    assert ("Except.ok ()" in lines[2 * i + 1]) == (expected[f.name] == "OK")
(a.out / "bindings.json").write_text(json.dumps({"order": order, "fresh": records, "dependencies": deps}, indent=2) + "\n")
print("13-module parser cone, three fresh modules, seven actual parse/validate controls PASS")
