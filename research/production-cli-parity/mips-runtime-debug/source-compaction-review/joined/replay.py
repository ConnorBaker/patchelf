"""Reuse the published review runner with the joined source and production selection."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
if len(sys.argv) != 5:
    sys.exit("usage: replay.py NEW_DIR SDK PRODUCT_LEAN BINARY")
catalogue = here.parent.parent / "qualified-mapped-removal" / "joined-5df"
selected = json.loads((catalogue / "manifest.json").read_text())
sources = sorted({(catalogue / value["path"]).parent for value in selected["sources"].values()})
fixtures = catalogue / selected["fixtures_root"]
with tempfile.TemporaryDirectory() as temp:
    runner = Path(temp)
    for name in ["binding.py", "fresh.py", "finish", "controls.py", "replay.sh", "Audit.lean"]:
        shutil.copy2(here.parent / name, runner / name)
    shutil.copy2(here / "selected.json", runner / "selected.json")
    for name, old, new in [
        ("binding.py", "68a28ee6:lean/", "41e772d7:lean/"),
        ("Audit.lean", ',"Plan"', ""),
    ]:
        f = runner / name
        text = f.read_text()
        assert text.count(old) == 1
        f.write_text(text.replace(old, new))
    subprocess.run([runner / "replay.sh", *sys.argv[1:], fixtures, *sources], check=True)
out = Path(sys.argv[1])
reference = json.loads((here / "receipt.json").read_text())
actual = json.loads((out / "controls.json").read_text())
for case, result in reference["controls"].items():
    for field in ["source", "native_status", "cert_status", "native_dest", "cert_dest"]:
        assert actual[case].get(field) == result.get(field), (case, field)
