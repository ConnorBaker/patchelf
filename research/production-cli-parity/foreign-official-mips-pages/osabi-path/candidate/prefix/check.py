"""Compare the scoped prefix route at the two actual Main entry points."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"
GROUP = ["--print-rpath", "--set-rpath", ".", "--set-os-abi", "gnu", "--print-os-abi"]
PREFIX = ["--allowed-rpath-prefixes", "@missing"]
CASES = {
    "plain": GROUP,
    "prefix": PREFIX + GROUP,
    "repeated": GROUP + PREFIX + ["--allowed-rpath-prefixes", "/a:/b"],
    "force": ["--force-rpath"] + GROUP,
    "force-prefix": PREFIX + ["--force-rpath"] + GROUP,
    "shrink": PREFIX + ["--shrink-rpath"] + GROUP,
    "extra-setter": PREFIX + ["--set-soname", "extra"] + GROUP,
    "missing-operand": ["source", "--allowed-rpath-prefixes"],
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--old-lib", type=Path, required=True)
    parser.add_argument("--new-lib", type=Path, required=True)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    raw = subprocess.check_output(["git", "-C", HERE, "show", "471decca:" + SOURCE])
    source = bytearray(gzip.decompress(raw))
    assert source[772:780] == bytes(8)
    source[772:780] = bytes.fromhex("01000000cd000000")
    assert sha(source) == "763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea"
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Driver.lean").write_text("import Patchelf.Main\n")
        (work / "source").write_bytes(source)
        for case, argv in CASES.items():
            results[case] = {}
            for name, lib in [("391", args.old_lib), ("3806", args.new_lib)]:
                dest = work / "out"
                dest.write_bytes(b"sentinel")
                options = ["--output", "out"] + argv
                if case != "missing-operand":
                    options.append("source")
                env = dict(os.environ, LEAN_PATH=str(lib.resolve()))
                cmd = [args.lean.resolve(), "--run", "Driver.lean", *options]
                p = subprocess.run(cmd, cwd=work, env=env, capture_output=True)
                data = dest.read_bytes()
                assert p.returncode == 0 or data == b"sentinel"
                assert (work / "source").read_bytes() == source
                results[case][name] = [p.returncode, p.stdout.decode(), p.stderr.decode(), sha(data)]
    for selected, plain in [("prefix", "plain"), ("repeated", "plain"), ("force-prefix", "force")]:
        assert results[selected]["391"][0] == 1
        assert results[selected]["3806"] == results[plain]["391"]
        assert results[selected]["3806"][0] == 0
    for case in ("plain", "force", "shrink", "extra-setter", "missing-operand"):
        assert results[case]["391"] == results[case]["3806"]
    destination = HERE / "controls.json"
    if args.record:
        destination.write_text(json.dumps(results, indent=2) + "\n")
    else:
        assert results == json.loads(destination.read_bytes())
    print("Eight argv cases matched the recorded Main observations.")

if __name__ == "__main__":
    main()
