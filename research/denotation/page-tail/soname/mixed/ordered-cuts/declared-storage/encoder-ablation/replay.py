"""Check equivalent extent guards against a flat d111 Lean interface prefix."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import struct
from pathlib import Path

here = Path(__file__).resolve().parent
parent = here.parent
mixed = parent.parent.parent
revision = "d11194a45377c8ad22f607ec3401e7c16eb21619"
parser = argparse.ArgumentParser(description=__doc__)
for arg in ["sdk", "flat", "repo"]:
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
env = os.environ | {"PATH": str(args.sdk.resolve()) + ":" + os.environ["PATH"]}
flat = args.flat.resolve()
digest = lambda data: hashlib.sha256(data).hexdigest()
flags = Path("Patchelf/CLI/Flags.lean")

def original(file):
    return subprocess.check_output(["git", "-C", args.repo, "show", revision + ":" + file])

def lean(work, prefix, *cmd):
    return subprocess.run([*cmd], cwd=work, check=True, env=env | {"LEAN_PATH":prefix})

src = original("lean/" + str(flags)).decode()
assert (flat / flags).read_text() == src
assert digest(src.encode()) == "e519b1f69b465811838fa0d4c03b06a57198105596b92e63dac336c7d21280e6"
start = src.index("  let fixed :=", src.index("def encodePathStorage "))
end = src.index('    "declared dynamic backing overlaps', start)
guard = "  need (encodingWrites layout (fun ok pos bytes => ok && !extra.overlaps ⟨pos,bytes.size⟩) true)\n"
trial = src[:start] + guard + src[end:]
assert digest(trial.encode()) == "2b7642f7fd7fbf2dbb4cb51431271a4e1b2d26a4aba0cf4e298b8a424536ebeb"
body = "open ClassView MappedPathSet Encoder in\n" + src[src.index("def encodePathStorage "):src.index("/-- A named cache is erased")]
body = body.replace("def encodePathStorage ", "def originalStorage ").replace("def placedStringPool ", "def originalPlacement ").replace("=> encodePathStorage src", "=> originalStorage src")
decls = "import Guard\nopen Patchelf.Elf\nnamespace Patchelf.CLI\n" + body
equations = """
theorem storage_eq : encodePathStorage = originalStorage := by
  funext src s layout index reads
  unfold encodePathStorage originalStorage
  simp only [← ExtentReview.clear_eq, ExtentReview.clear]
  rfl

theorem placement_eq : @placedStringPool = @originalPlacement := by
  unfold placedStringPool originalPlacement
  rw [storage_eq]
  rfl
end Patchelf.CLI
"""
with tempfile.TemporaryDirectory(prefix="extent-encoder-") as tmp:
    w = Path(tmp)
    alt = w / "trial"
    # Keep original interfaces read-only. Rebuild just the changed module.
    for folder in ("Cli", "Patchelf"):
        for p in (flat / folder).rglob("*"):
            if p.is_file() and not (p.parent == flat / flags.parent and p.name.startswith("Flags.")):
                q = alt / p.relative_to(flat)
                q.parent.mkdir(parents=True, exist_ok=True)
                q.symlink_to(p.resolve())
    (alt / flags).write_text(trial)
    (w / "version").write_bytes(original("version"))
    lean(alt, str(alt), "lean", "-DwarningAsError=true", "-o", flags.with_suffix(".olean"), flags)
    shutil.copy2(here / "Guard.lean", w)
    for prefix, name, proof in [(flat, "Original", "\ntheorem storage_eq : encodePathStorage = originalStorage := rfl\ntheorem placement_eq : @placedStringPool = @originalPlacement := rfl\nend Patchelf.CLI\n"), (alt, "Full", equations)]:
        path = str(w) + ":" + str(prefix)
        (w / (name + ".lean")).write_text(decls + proof)
        for module in ("Guard", name):
            lean(w, path, "lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean")
        lean(w, path, "leanchecker", name)
    receipt = json.loads((parent / "root-vm.json").read_text())
    records = []
    with tarfile.open(mixed / "fixtures.tar.gz") as archive:
        base = archive.extractfile("base").read()
    for record in receipt["cases"]:
        name = record["name"]
        width, *marks = name.removeprefix("width").split("-")
        before = bytearray(base)
        before[0xf0+24+4] = 17
        struct.pack_into("<HQQ", before, 0xf0+24+6, 8, 0x400210, int(width))
        for offset in filter(None, marks):
            before[0x198+int(offset)] = 0xb7
        assert digest(before) == record["source"]
        source = w / name
        source.write_bytes(before)
        pair = []
        for prefix in (flat, alt):
            dest = w / "dest"
            dest.write_bytes(b"local sentinel")
            dest.chmod(0o644)
            run = subprocess.run(["lean", "--run", mixed / "Run.lean", "--set-rpath", receipt["request"], "--output", dest, source],
                                 cwd=w, env=env | {"LEAN_PATH":str(prefix)}, capture_output=True, text=True, timeout=30)
            assert source.read_bytes() == before and not run.stdout
            assert [run.returncode, run.stderr.strip()] == [record["status"], record["stderr"]]
            data = dest.read_bytes()
            if run.returncode:
                assert data == b"local sentinel"
            else:
                assert digest(data) == record["output"]
                if name == "width96-160-200":
                    (w/"marked.out").write_bytes(data)
            pair.append([name, run.returncode, run.stderr.strip(), digest(data), dest.stat().st_mode & 0o777])
        assert pair[0] == pair[1]
        records.append(pair[0])
    assert records == json.loads((here / "controls.json").read_text())
    lean(w, str(w)+":"+str(alt), "lean", "--run", here/"Timing.lean", w/"width96-160-200", w/"marked.out")
print("PASS both kernels, exact original/candidate Flags and twelve normal commands")
