"""Observe how a supported query changes explicit output on the same GNU package."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def measure(editors, files, root):
    result = []
    sentinel = b"no publication"
    stamp = 946684800000000000
    dest = root / "output"
    env = {k: v for k, v in os.environ.items() if k != "PATCHELF_DEBUG"}
    flags = ([], ["--print-os-abi"], ["--debug"], ["--no-sort"],
             ["--page-size", "4096"], ["--print-interpreter"], ["--print-execstack"])
    for src in files:
        data = src.read_bytes()
        for args in flags:
            for editor in editors:
                exe = editor.resolve()
                dest.write_bytes(sentinel)
                os.utime(dest, ns=(stamp,stamp))
                p = subprocess.run([exe, *args, "--output", dest, src], env=env, text=True, capture_output=True)
                contents = dest.read_bytes()
                row = {"input": src.name, "input_sha256": hashlib.sha256(data).hexdigest(),
                       "editor_sha256": hashlib.sha256(exe.read_bytes()).hexdigest(),
                       "flags": args, "status": p.returncode, "stdout": p.stdout, "stderr": p.stderr,
                       "copied": contents == data,
                       "untouched": contents == sentinel and dest.stat().st_mtime_ns == stamp}
                assert row["copied"] if not row["status"] else row["untouched"]
                result.append(row)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("receipt", type=Path)
    p.add_argument("--editor", type=Path, action="append", required=True)
    p.add_argument("--input", type=Path, action="append", required=True)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="gnu-output-queries-") as d:
        result = measure(args.editor, [f.resolve() for f in args.input], Path(d))
        args.receipt.write_text(json.dumps(result, indent=2).replace(str(d), "<output-directory>")+"\n")
