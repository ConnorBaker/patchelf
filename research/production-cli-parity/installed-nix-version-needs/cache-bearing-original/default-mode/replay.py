"""Run both ordinary commands on copies of the CLI and library fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
p.add_argument("editor", type=Path)
p.add_argument("originals", type=Path, help="directory containing cli-cached and lib-cached")
p.add_argument("requests", type=Path, help="directory containing cli/request and lib/request")
p.add_argument("destination", type=Path, help="fresh output directory")
args = p.parse_args()
args.destination.mkdir(parents=True, exist_ok=False)
reference = json.loads(Path(__file__).with_name("native.json").read_text())
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(args.editor.read_bytes()) == reference["editor_sha256"]
for name, case in reference["cases"].items():
    source = args.originals / (name + "-cached")
    text = (args.requests / name / "request").read_bytes()
    assert digest(source.read_bytes()) == case["source_sha256"]
    assert digest(text) == case["request_sha256"]
    for mode, flags in [("default", []), ("forced", ["--force-rpath"])]:
        output = args.destination / (name + "." + mode)
        subprocess.run([args.editor, *flags, "--set-rpath", text, "--output", output, source], check=True)
        assert digest(output.read_bytes()) == case[mode + "_sha256"]
    assert digest(source.read_bytes()) == case["source_sha256"]
