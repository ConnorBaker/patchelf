"""Run the two flag orders against the four malformed inputs from replay.py."""
import argparse
import json
from pathlib import Path
import subprocess
from replay import Elf, sha

parser = argparse.ArgumentParser(description=__doc__)
for name in ("cases", "tool", "out"):
    parser.add_argument("--" + name, required=True, type=Path)
args = parser.parse_args()
args.out.mkdir(exist_ok=False)
result = {"binary": sha(args.tool.read_bytes()), "cases": {}}
for fmt in ("le64", "be64", "le32", "be32"):
    source = (args.cases / (fmt + "-sht-unaligned")).resolve()
    original = source.read_bytes()
    name = bytes.fromhex(Elf(original).semantic_needed(True)[0]).decode("ascii")
    replace = ["--replace-needed", name, name[1:]]
    for order, flags in [("print-first", ["--print-needed", *replace]),
                         ("replace-first", [*replace, "--print-needed"])]:
        dest = args.out / (fmt + "-" + order)
        sentinel = b"existing destination\n"
        dest.write_bytes(sentinel)
        p = subprocess.run([args.tool.resolve(), *flags, "--output", dest, source], capture_output=True)
        assert source.read_bytes() == original
        result["cases"][fmt + "/" + order] = {
            "source": sha(original), "exit": p.returncode, "stdout": p.stdout.hex(),
            "stderr": p.stderr.decode(errors="backslashreplace").strip(),
            "sentinel_intact": dest.read_bytes() == sentinel}
(args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
