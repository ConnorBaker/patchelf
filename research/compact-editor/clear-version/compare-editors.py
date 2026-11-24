"""Compare the same GNU loader observations on two Lean editors and pinned C++."""
from pathlib import Path
import hashlib
import json
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
helpers = runpy.run_path(str(Path(__file__).with_name("replay.py")))
from comparison import library, upstream
from rename import fixture

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def measure(tool, stage, probe, inputs, requests):
    results = {}
    for style, src in inputs:
        for label, options, query in requests:
            dst = stage / "out.so"
            dst.write_bytes(b"sentinel")
            edit = subprocess.run([tool, *options, "--output", dst, src], capture_output=True)
            row = {"status": edit.returncode}
            if edit.returncode:
                row.update(stderr=edit.stderr.decode(errors="replace").strip(),
                           destination_preserved=dst.read_bytes() == b"sentinel")
            else:
                lookup = subprocess.run([probe, dst, query], capture_output=True)
                row.update(consumer_status=lookup.returncode, lookup=lookup.stdout.decode().split())
            results[style + "/" + label] = row
    return {"sha256": digest(tool), "observations": results}

compact, archive = (Path(arg).resolve() for arg in sys.argv[1:])
with tempfile.TemporaryDirectory(prefix="compact-compare-") as tmp:
    stage = Path(tmp)
    reference = upstream(stage)
    previous = stage / "previous"
    with previous.open("wb") as stream:
        subprocess.run(["zstd", "-dc", archive], stdout=stream, check=True)
    previous.chmod(0o755)
    assert digest(previous) == "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981"
    sources = [(s, stage / (s + ".so")) for s in ("gnu", "sysv", "both")]
    for style, file in sources:
        fixture(file, style, library)
    probe = stage / "lookup"
    subprocess.run(["cc", "-xc", "-", "-ldl", "-o", probe], input=helpers["PROBE"], text=True, check=True)
    mapping = stage / "map"
    mapping.write_text("vapi fresh_api\n")
    rename = ["--rename-dynamic-symbols", mapping]
    clear = ["--clear-symbol-version", "vapi"]
    cases = [("clear", clear, "vapi"), ("rename", rename, "fresh_api"), ("clear-rename", clear+rename, "fresh_api")]
    print(json.dumps({label:measure(tool,stage,probe,sources,cases)
                      for label,tool in [("reference",reference),("previous",previous),("compact",compact)]},
                     indent=2))
