"""Check source-table selection using the Nix fixtures of the independent consumer replay."""
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
spec = runpy.run_path(str(here.parent / "consumer/replay.py"))
run, repo = spec["run"], spec["ROOT"]
tool = repo / "editor/.lake/build/bin/patchelf"
assert spec["sha"](tool.read_bytes()) == spec["SELECTED"]
builder = Path("/nix/store/jbcx062jzh1gv5rjmbri2rcpc9gjrx3n-patchelf-0.19.2/bin/patchelf")
bootstrap = runpy.run_path(str(spec["PACKAGE"] / "resident-7913/package.py"))
with tempfile.TemporaryDirectory(prefix="patchelf-table-law-inputs-") as tmp:
    w = Path(tmp)
    cached, short = w / "cached.so", w / "short.so"
    run(builder, "--build-resolution-cache", "--output", cached, spec["PNG"])
    assert spec["sha"](cached.read_bytes()) == "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
    allowed = run(tool, "--print-rpath", cached).stdout.decode().strip().split(":")[1]
    run(tool, "--no-clobber-old-sections", "--allowed-rpath-prefixes", allowed, "--shrink-rpath", "--output", short, cached)
    cases = [short]
    for name in ("nominal", "rounded", "copy"):
        fixture = w / name
        fixture.write_bytes(spec["transpose"](short.read_bytes(), name))
        cases.append(fixture)
    stripped = w / "stripped"
    boot = bootstrap["BOOT"]
    target = bootstrap["pad"](bootstrap["rpath"](tool, boot), 800)
    run(tool, "--page-size", "8192", "--set-rpath", target, "--output", stripped, boot)
    run(bootstrap["Q"], bootstrap["STRIP"], stripped)
    cases.append(stripped)
    rows = subprocess.check_output(["lean", "--run", here / "Cases.lean", *cases], text=True).splitlines()
    expected = [
        "64 504 64 (some 64) 64 true true",
        "397776 504 397776 (some 463312) 463312 false true",
        "397776 504 397776 none 397776 false false",
        "462848 504 462848 none 462848 false false",
        "303104 784 4579328 (some 4579328) 4579328 true true"]
    for path, row in zip(cases, rows, strict=True):
        print(path.name, row)
    assert rows == expected
