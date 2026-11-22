"""Compare upstream ADD against the path and the loaded object at its index field."""
import argparse
import json
import runpy
import subprocess
import tempfile
from pathlib import Path

fixture = runpy.run_path(str(Path(__file__).with_name("replay.py")))
expected = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"


def compare(reference, work):
    assert fixture["sha"](reference.read_bytes()) == expected
    rows = {}
    for _, _, _, source in fixture["sources"](work):
        dest = work / (source.name + ".upstream")
        original = source.read_bytes()
        assert fixture["guest"](source) == "37 100"
        subprocess.run([reference, "--add-rpath", "x", "--output", dest, source], check=True)
        path = subprocess.check_output([reference, "--print-rpath", dest], text=True).strip()
        loaded = fixture["guest"](dest)
        assert source.read_bytes() == original and (path, loaded) == ("$ORIGIN:x", "37 108")
        rows[source.name] = dict(source=fixture["sha"](original), output=fixture["sha"](dest.read_bytes()),
                                 printed_path=path, provider_and_object=loaded)
    return dict(reference_sha256=expected, cases=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-upstream-stored-index-") as scratch:
        print(json.dumps(compare(args.reference.resolve(), Path(scratch)), indent=2, sort_keys=True))
