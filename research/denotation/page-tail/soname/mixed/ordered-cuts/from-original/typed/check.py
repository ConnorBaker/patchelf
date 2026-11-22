"""Rebuild the typed experiment over the archived 92d product and registered-winner proof tiers."""
import argparse
import gzip
import hashlib
import json
import os
import runpy
import shutil
import struct
import subprocess
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDERED = HERE.parent.parent
NORMAL = ORDERED / "normal-native-92d3438f4/main.json.gz"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def forecast(source):
    old = "OriginalField.withCut src raw (P:=fun e=>PLift e.IsValid) (CutValidity.source src raw)"
    assert source.count(old) == source.count("import CutValidity\n") == 1
    return source.replace(old, "ForecastCut.qualify src raw").replace("import CutValidity\n", "import ForecastCut\n")

def inputs(dest):
    with tarfile.open(ORDERED.parent / "fixtures.tar.gz") as archive:
        base = archive.extractfile("base").read()
    assert digest(base) == "0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    for name, width, expected in [
        ("original", 1, "f71b36ae5f6eac03e40886d9e6ca1121c9f7e1f8eda310e6b4380253ec1bba25"),
        ("word", 8, "7d39b950944a0dc4ae745d1e15609b19949a807bfbe52d83c229f313a03e2716"),
    ]:
        image = bytearray(base)
        image[0xf0 + 24 + 4] = 17
        struct.pack_into("<HQQ", image, 0xf0 + 24 + 6, 8, 0x400210, width)
        assert digest(image) == expected
        (dest / name).write_bytes(image)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
    ap.add_argument("--tier", type=Path, action="append", required=True,
                    help="Flat, already verified 92d product and registered-winner proof directories, in import order")
    args = ap.parse_args()
    tiers = [p.resolve() for p in args.tier]
    sdk = args.sdk.resolve()
    ledger = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
    assert digest((sdk / "lean").read_bytes()) == ledger["sdk"]
    with tempfile.TemporaryDirectory(prefix="patchelf-cut-types-") as tmp:
        work = Path(tmp)
        env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [work, *tiers])),
                            "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
        def run(cmd, *, capture=False):
            return subprocess.run(cmd, cwd=work, env=env, text=True, check=True, capture_output=capture)
        def build(name):
            run([sdk / "lean", "--root=" + str(work), "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"])

        owned = ["DynamicValidity", "CutRows", "EditRows", "PoolEdit", "CutLayout", "CutValidity",
                 "VerifiedCut", "ForecastCut", "CutWire", "CutReadback", "CutControls", "CutWireControl"]
        for name in owned:
            shutil.copyfile(HERE / (name + ".lean"), work / (name + ".lean"))
            build(name)
        prepared = next(t / "Prepared.lean" for t in tiers if (t / "Prepared.olean").is_file())
        (work / "PreparedForecast.lean").write_text(forecast(prepared.read_text()))
        build("PreparedForecast")
        collect = runpy.run_path(str(HERE.parent / "prepared/bind.py"))["collect"]
        fresh = collect(list(ledger["roots"]), [work, *tiers], sdk, NORMAL)
        assert fresh == ledger, "actual direct imports, sources, compiler facets or cost changed"
        shutil.copyfile(HERE / "TypedAudit.lean", work / "TypedAudit.lean")
        run([sdk / "lean", "-DwarningAsError=true", "TypedAudit.lean"])
        wire_audit = (work / "TypedAudit.lean").read_text()
        wire_audit = wire_audit.replace("import CutControls", "import CutWireControl\nimport PreparedForecast")
        wire_audit = wire_audit.replace("`CutControls]", "`CutWireControl,`PreparedForecast]")
        (work / "AuditComparison.lean").write_text(wire_audit)
        run([sdk / "lean", "-DwarningAsError=true", "AuditComparison.lean"])
        run([sdk / "leanchecker", "Prepared", "PreparedForecast", "CutControls", "CutWireControl"])
        inputs(work)
        observations = run([sdk / "lean", "--run", "CutControls.lean", "original", "word"], capture=True)
        assert observations.stdout == (HERE / "controls.txt").read_text()
        damaged = run([sdk / "lean", "--run", "CutWireControl.lean", "original"], capture=True)
        assert damaged.stdout == (HERE / "wire-control.txt").read_text()
        runner = (HERE.parent / "prepared/PreparedCase.lean").read_text()
        (work / "ActualRun.lean").write_text(runner)
        (work / "ForecastRun.lean").write_text(runner.replace("import Prepared\n", "import PreparedForecast\n"))
        for case in json.loads((HERE / "whole-results.json").read_text()):
            raw = case["request"]
            if raw.startswith("x × "):
                raw = "x" * int(raw.removeprefix("x × "))
            for name in ["ActualRun", "ForecastRun"]:
                dest = work / (name + ".out")
                result = run([sdk / "lean", "--run", name + ".lean", case["source"], raw, dest], capture=True)
                assert result.stdout.strip() == case["meaning"]
                assert digest(dest.read_bytes()) == case["outputSHA256"]
        print("Verified all bound inputs, five pairs of complete prepared outputs, typed validity and wire controls.")

if __name__ == "__main__":
    main()
