"""Run the package consumer against the source and four original-metadata variants."""
import argparse
import hashlib
import importlib.util
import json
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
review = here.parent / "public-review"
spec = importlib.util.spec_from_file_location("payload_review", review / "replay.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def cases(lean, case_module, bash):
    original = bash.read_bytes()
    assert digest(original) == fixtures.BASH
    previous = json.loads((review / "joined.json").read_text())
    inputs = [(None, original, "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc", "")]
    for row in previous["cases"]:
        key = (row["size"], row["delta"])
        src, _, _ = fixtures.fixture(original, *key)
        assert digest(src) == row["original"]
        err = {(1, 0): "original row permissions", (0, 1): "program payload or metadata outside the original file"}.get(key, "")
        inputs.append((key, src, row["output"], err))
    results = []
    with tempfile.TemporaryDirectory(prefix="package-payload-cases-") as d:
        path, dest = Path(d) / "source", Path(d) / "destination"
        for key, src, reference, error in inputs:
            path.write_bytes(src)
            dest.write_bytes(fixtures.SENTINEL)
            call = subprocess.run([lean, "--run", case_module, path, dest], capture_output=True, text=True)
            after = dest.read_bytes()
            assert path.read_bytes() == src
            if error:
                assert call.returncode != 0 and error in call.stderr and after == fixtures.SENTINEL, (key, call)
            else:
                assert call.returncode == 0 and digest(after) == reference and "agree" in call.stdout, (key, call)
            results.append({"original": digest(src), "os_interval_case": list(key) if key is not None else None, "exit": call.returncode,
                "output": digest(after), "reader": call.stdout.strip(), "error": call.stderr.strip()})
    return results

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path)
    p.add_argument("module", type=Path)
    p.add_argument("bash", type=Path)
    a = p.parse_args()
    print(json.dumps(cases(a.lean, a.module, a.bash), indent=2))
