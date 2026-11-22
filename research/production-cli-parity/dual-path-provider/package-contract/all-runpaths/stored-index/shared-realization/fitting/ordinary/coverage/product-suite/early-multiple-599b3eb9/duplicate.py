"""Compare native path edits on the exact duplicate-tag ELF, including a counted argv file."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def observe(editor, src):
    printed = subprocess.run([editor, "--print-rpath", src], capture_output=True, check=True)
    dynamic = subprocess.check_output(["readelf", "-Wd", src], text=True)
    return {"sha": sha(src.read_bytes()), "size": src.stat().st_size,
            "printed": printed.stdout.hex(), "rows": re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*?)\]", dynamic)}

def main(selected, candidate, fixture, report):
    with tempfile.TemporaryDirectory() as folder:
        w = Path(folder)
        src = w / "dup"
        src.write_bytes(gzip.decompress(fixture.read_bytes()))
        assert sha(src.read_bytes()) == "f7b5a27ac71336d5a7d9eb66802746803c60ae0face66acd9056adb7bf770ed4"
        operand = w / "counted"
        operand.write_bytes(b"$ORIGIN/.\x00tail")
        cases = {}
        for label, args in [("forceSame", ["--force-rpath", "--set-rpath", "$ORIGIN/."]),
                            ("forceDifferent", ["--force-rpath", "--set-rpath", "ab"]),
                            ("counted", ["--set-rpath", "@" + str(operand)])]:
            results = {}
            for name, editor in [("selected", selected), ("candidate", candidate)]:
                out = w / "output"
                out.write_bytes(b"replacement sentinel\n")
                out.chmod(0o640)
                cp = subprocess.run([editor, *args, "--output", out, src], capture_output=True)
                results[name] = {"status": cp.returncode, "stdout": cp.stdout.hex(), "stderr": cp.stderr.hex()}
                assert cp.returncode == 0, results[name]
                results[name].update(observe(editor, out))
            assert results["selected"] == results["candidate"], results
            cases[label] = results
        original = observe(selected, src)
        assert len(original["rows"]) > 1 and cases["forceSame"]["candidate"]["sha"] == original["sha"]
        assert cases["forceDifferent"]["candidate"]["sha"] != original["sha"]
        assert cases["counted"]["candidate"]["size"] == 200336
        report.write_text(json.dumps({"original": original, "countedHex": operand.read_bytes().hex(), "cases": cases}, indent=2) + "\n")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ["selected", "candidate", "fixture", "report"]:
        parser.add_argument(name, type=Path)
    main(**vars(parser.parse_args()))
