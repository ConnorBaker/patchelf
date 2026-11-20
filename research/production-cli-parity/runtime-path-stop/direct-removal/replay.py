"""Verify on a built 878d0002 output and optionally build the single two-function benchmark."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--product", type=Path, required=True, help="built 878d0002 Lean project root")
parser.add_argument("--sdk", type=Path, required=True, help="pinned Lean 4.29.1 installation directory")
parser.add_argument("--out", type=Path, required=True)
parser.add_argument("--benchmark", action="store_true")
args = parser.parse_args()
work = args.out.resolve()
work.mkdir(parents=True, exist_ok=False)
project = args.product.resolve()
sdk = args.sdk.resolve() / "bin"
product = project / ".lake/build"
env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, (work, product / "lib/lean")))}
old = subprocess.check_output(["git", "-C", repo, "show", "a2ff2ebd:lean/Patchelf/Elf/RuntimePathStop.lean"], text=True)
body = old[old.index("structure Plan "):old.index("end Patchelf.Elf.ClassView.RuntimePathStop")]
body = body.replace("def remove (src", "def scannedRemoval (src", 1)
assert body in (here / "PreviousStop.lean").read_text()
current = (project / "Patchelf/Elf/RuntimePathStop.lean").read_bytes()
assert current == subprocess.check_output(["git", "-C", repo, "show", "878d0002:lean/Patchelf/Elf/RuntimePathStop.lean"])
for module in ("PreviousStop", "GeneratedPrefix", "RuntimeStopProof", "DirectStop"):
    if module == "GeneratedPrefix":
        source = (here.parent / "generated-prefix/GeneratedPrefix.lean").read_text()
        source = source.replace("import Patchelf.Elf.RuntimePathStop", "import PreviousStop", 1)
    else:
        source = (here / (module + ".lean")).read_text()
    (work / (module + ".lean")).write_text(source)
    print(module, hashlib.sha256(source.encode()).hexdigest(), flush=True)
    subprocess.run([sdk / "lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                   cwd=work, env=env, check=True)
if args.benchmark:
    import re
    (work / "Benchmark.lean").write_bytes((here / "Benchmark.lean").read_bytes())
    for module in ("PreviousStop", "Benchmark"):
        subprocess.run([sdk / "lean", "-c", module + ".c", module + ".lean"], cwd=work, env=env, check=True)
        subprocess.run([sdk / "leanc", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", "-c", module + ".c", "-o", module + ".o"],
                       cwd=work, check=True)
    deps = set()
    def visit(module):
        if module in deps: return
        deps.add(module)
        text = (project / (module.replace(".", "/") + ".lean")).read_text()
        for group in re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([\w. ]+)", text, re.M):
            for member in group.split():
                if member.startswith("Patchelf."): visit(member)
    visit("Patchelf.Elf.RuntimePathStop")
    objects = [product / "ir" / (m.replace(".", "/") + ".c.o.export") for m in sorted(deps)]
    subprocess.run([sdk / "leanc", "-o", "bench", "Benchmark.o", "PreviousStop.o", *objects], cwd=work, check=True)
    subprocess.run(["python3", here / "benchmark.py", work / "bench", work / "cases"], check=True)
