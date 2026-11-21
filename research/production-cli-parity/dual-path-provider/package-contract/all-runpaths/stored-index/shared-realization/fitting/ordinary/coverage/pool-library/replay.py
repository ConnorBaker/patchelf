"""Compare the three decisions on the same first move writer and the same frozen imports."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=here, text=True).strip())
p = argparse.ArgumentParser(description=__doc__)
for arg in ("sdk", "lower", "zstd"):
    p.add_argument(arg, type=lambda path: Path(path).resolve())
a = p.parse_args()
baseline = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
candidate = "0739ebec9b03edebe37402f293ebdbf21099fbef"


def source(pin, module):
    return subprocess.check_output(["git", "show", f"{pin}:lean/Patchelf/Elf/{module}.lean"], cwd=repo, text=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def move_prefix(pin):
    code = source(pin, "MappedPathSet").split("def moveRawPool ", 1)[1]
    return code.split("  let out ← DynamicRows.write src words reads\n", 1)[0]


records = json.loads(gzip.decompress((here.parents[1]/"eligibility/product-bindings.json.gz").read_bytes()))
todo, seen = ["Patchelf.Elf.MappedPathSet"], set()
while todo:
    n = todo.pop()
    if n in seen:
        continue
    seen.add(n)
    info = records[n]
    path = a.lower.joinpath(*n.split("."))
    for ext, want in info["facets"].items() | {(".lean", info["source"])}:
        assert digest(path.with_suffix(ext)) == want, (n, ext)
    todo.extend(info["direct"])
print("Shared project modules and physical lines", len(seen), sum(records[n]["physical"] for n in seen), flush=True)
assert digest(a.zstd) == "e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f"
body = move_prefix(candidate)
assert body == move_prefix(baseline)
license_source = (here.parent/"pool-choice/License.lean").read_text()
assert license_source.split("  unfold Licensed\n")[1].split("\ndef write ")[0].strip() in source(candidate, "StoredNeeded")
with tempfile.TemporaryDirectory(prefix="elf-pool-library-") as temp:
    d = Path(temp)
    env = os.environ | {"LEAN_PATH": f"{d}:{a.lower}", "PATH": f"{a.sdk}:{os.environ['PATH']}"}

    def run(*args):
        subprocess.run(args, check=True, env=env, cwd=d)

    for name in ("SpanTrial", "Intersection", "Cases"):
        shutil.copyfile(here/f"{name}.lean", d/f"{name}.lean")
    (d/"License.lean").write_text(license_source)
    body = body.replace("Except String ByteArray := do", "Except String (StoredNeeded.Words × List Span) := do", 1)
    body = body.replace("let originalOwners ← ownedSectionSymbols src", "let _ ← ownedSectionSymbols src")
    ns = "Patchelf.Elf.ClassView.MappedPathSet"
    (d/"Geometry.lean").write_text(f"import Patchelf.Elf.MappedPathSet\nopen Patchelf.Elf Patchelf\nnamespace {ns}\ndef moveWrites "
                                  + body + f"  return (words,reads)\nend {ns}\n")
    for name in ("Geometry", "License", "SpanTrial", "Intersection"):
        run(a.sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o", name+".olean", name+".lean")
        run(a.sdk/"leanchecker", name)
    (d/"Audit.lean").write_text("import License\nimport SpanTrial\nimport Intersection\n" + "".join(
        f"#print axioms {ns}.{decl}\n" for ns, decls in [
            ("LicenseTrial", ["decideAt", "write", "write_eq"]),
            ("SpanTrial", ["decideAt", "write", "write_eq"]),
            ("Overlap", ["Agrees", "decideAt", "license", "write", "write_eq"])] for decl in decls))
    run(a.sdk/"lean", "-DwarningAsError=true", "Audit.lean")
    run(a.sdk/"lean", "-DwarningAsError=true", "--run", "Cases.lean", a.zstd)
