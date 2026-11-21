"""Run on the recorded field-image, source-layout, reelection and observer prefix."""
import hashlib
import json
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
pins = json.loads((here / "bindings.json").read_text())
result = json.loads((here / "results.json").read_text())
built = set()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build(name):
    if name in built or name not in pins:
        return
    pin = pins[name]
    for dep in pin["imports"]:
        build(dep)
    source = Path(name + ".lean")
    source.write_bytes((here / source).read_bytes())
    assert sha(source) == pin["source"], name
    if pin["artifact"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", source], check=True)
        assert sha(source.with_suffix(".olean")) == pin["artifact"], name
    built.add(name)

build("FinishCases")
build("CountedTail")
for kernel in ("Chosen", "Finished", "FinishSource", "CountedTail"):
    subprocess.run(["leanchecker", kernel], check=True)
for file, record in result["sources"].items():
    assert sha(Path(file)) == record["sha256"]
    run = subprocess.run(["lean", "-DwarningAsError=true", "--run", "FinishCases.lean", file, record["mode"]],
                         capture_output=True, text=True, check=True)
    assert run.stdout.splitlines() == record["outputs"], (file, run.stdout)
print("Replayed all eight source-admitted allocator outputs and four counted-suffix withdrawals.")
