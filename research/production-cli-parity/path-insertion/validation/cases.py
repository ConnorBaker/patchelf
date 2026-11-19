"""Replay pinned sources, corrupt only a copied LOAD and exercise a missing provider."""
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

lean, writer, true_file, apt_file = sys.argv[1:]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(*args):
    return subprocess.check_output(args, text=True).strip()


def observe(*args):
    return run(lean, "-j1", "-DwarningAsError=true", "--run", "ObserveGeometry.lean", *args)


prior = json.loads(Path("../observations.json").read_text())
assert sha(writer) == prior["executable_sha256"]
result = {"writer": sha(writer), "request": "$ORIGIN/lib", "cases": {}}
with tempfile.TemporaryDirectory() as work:
    for name, src in [("true", true_file), ("apt", apt_file)]:
        ref = prior["cases"][name]
        assert sha(src) == ref["source"]["sha256"]
        out = Path(work) / name
        run(writer, "--set-rpath", "$ORIGIN/lib", "--output", out, src)
        assert sha(out) == ref["published"]["sha256"]
        out.chmod(0o700)
        run(out, "--version")
        good = observe(src, out)
        assert good.startswith("source=true binding=true sections=true programs=true validate=true strict=true outside=none\n")
        # Field location is from the ELF64LE header and the independently selected owner.
        owner = int(re.search(r"load=(\d+)", good).group(1))
        pool = int(re.search(r"pool=(\d+)", good).group(1))
        a = Path(src).read_bytes()
        b = bytearray(out.read_bytes())
        phoff = struct.unpack_from("<Q", a, 32)[0]
        stride = struct.unpack_from("<H", a, 54)[0]
        field = phoff + stride * owner + 32
        assert b[field:field+8] != a[field:field+8]
        b[field:field+8] = a[field:field+8]
        damaged = Path(work) / (name + "-old-load-size")
        damaged.write_bytes(b)
        bad = observe(src, damaged)
        assert bad.startswith(f"source=true binding=false sections=true programs=false validate=false strict=false outside=some {pool}\n")
        assert sha(src) == ref["source"]["sha256"]
        result["cases"][name] = dict(source=sha(src), emitted=sha(out), control=sha(damaged),
                                      good=good, bad=bad, filesz_byte_offset=field)
    provider = "libpatchelf-validation-observer-absent-915e0821.so"
    missing = Path(work) / "missing-provider"
    run(writer, "--add-needed", provider, "--output", missing, true_file)
    missing.chmod(0o700)
    accepted = observe("--validate", missing)
    proc = subprocess.run([missing], capture_output=True, text=True, env={"LC_ALL": "C"})
    assert accepted == "validate=true strict=true"
    assert proc.returncode == 127 and provider in proc.stderr and "cannot open" in proc.stderr
    result["missing_provider"] = dict(sha256=sha(missing), provider=provider, verdict=accepted,
                                      exit=proc.returncode, loader_report=proc.stderr.split(": ", 1)[1].strip())
print(json.dumps(result, indent=2))
