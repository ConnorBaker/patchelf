"""Which old RPATH survives an ordinary unforced SET alongside RUNPATH?"""
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REV = "2b4b49d36b62690860414dd127f567be4f1f3208"


def describe(path):
    value = json.loads(subprocess.check_output([sys.executable, "-B", HERE / "package.py", path], cwd=path.parent))
    assert value["linux"] == 0
    return dict(paths=[r for r in value["rows"] if r[0] in (15, 29)],
                provider=value["provider"], object=value["object"], sha256=value["sha"])


def measure(work):
    repo = next(p.parent for p in HERE.parents if p.name == "research")
    fitted = next(p for p in HERE.parents if p.name == "fitted-bits")
    main = runpy.run_path(str(HERE / "package.py"))["make"](fitted, work / "package")
    base = main.read_bytes()
    for filename in ["patchelf.cc", "patchelf.h", "elf.h"]:
        (work / filename).write_bytes(subprocess.check_output(["git", "-C", repo, "show", REV + ":src/" + filename]))
    exe = work / "upstream"
    subprocess.run(["c++", "-std=c++17", "-O1", work / "patchelf.cc", "-o", exe], check=True)
    results = {}
    for primary, secondary in [(30, 8), (8, 30), (8, 8), (30, 30)]:
        original = bytearray(base)
        struct.pack_into("<Q", original, 448, primary)
        struct.pack_into("<Q", original, 560, secondary)
        source, out = main.parent / "input", main.parent / "output"
        source.write_bytes(original)
        source.chmod(0o755)
        out.unlink(missing_ok=True)
        subprocess.run([exe, "--no-clobber-old-sections", "--set-rpath", "sampled", "--output", out, source], check=True)
        before, after = describe(source), describe(out)
        assert [r[1] for r in before["paths"]] == [primary, secondary]
        assert (before["provider"], after["provider"]) == (99 if primary == 8 else 35, 99)
        assert (source.read_bytes() == out.read_bytes()) == (primary == 8)
        expected = ["sampled", "original/long" if (primary, secondary) == (8, 30) else "sampled"]
        assert [r[2] for r in after["paths"]] == expected
        results[f"{primary},{secondary}"] = dict(original=before, upstream=after)
    return {"upstream": REV, "cases": results}


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        print(json.dumps(measure(Path(d)), sort_keys=True, indent=2))
