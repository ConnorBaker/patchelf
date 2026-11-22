"""Compare the section-linked name with glibc's lookup after dropping the SHT declaration."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from overlap import HERE, observations

PROBE = """import LinkedOccurrence
open SourceWindow.LinkedName
def main (args : List String) : IO UInt32 := do
  let [path, expected] := args | return 2
  let file ← IO.FS.readBinFile path
  match read 2 1 file with
  | none => IO.println "no linked name"
  | some name =>
    if name != expected.toUTF8 then return 1
    IO.println "original linked name"
  return 0
"""


def compare(lean, libraries):
    prior = json.loads(gzip.decompress((HERE.parent / "verified.json.gz").read_bytes()))
    results = {}
    with tempfile.TemporaryDirectory(prefix="patchelf-sectionless-") as temp:
        root = Path(temp)
        probe = root / "Check.lean"
        probe.write_text(PROBE)
        for label in ("all32", "last31"):
            g = prior["geometry"][label]
            registered = prior["registered"][label + ".so"]
            original = Path(registered["output"]).read_bytes()
            assert sha256(original).hexdigest() == registered["sha256"]
            assert original[:6] == b"\x7fELF\x02\x01"
            stripped = bytearray(original)
            stripped[40:48] = bytes(8)  # e_shoff
            stripped[58:64] = bytes(6)  # e_shentsize, e_shnum, e_shstrndx
            native = []
            for state, data in [("original", original), ("sectionless", stripped)]:
                path = root / f"{label}-{state}.so"
                path.write_bytes(data)
                name = subprocess.check_output([lean, "--run", probe, path, g["export"]],
                    env=dict(os.environ, LEAN_PATH=libraries), text=True).strip()
                window, result, runpath = observations(path, g["va"], g["export"])
                native.append((window, result, runpath))
                assert name == ("original linked name" if state == "original" else "no linked name")
                assert result == 42 and runpath == g["old"]
                results[path.name] = dict(sha256=sha256(data).hexdigest(), linked=name,
                    nativeExportResult=result, liveRunpath=runpath, window=window.hex())
            assert native[0] == native[1]
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean")
    parser.add_argument("libraries", help="authenticated linked-symbol Lean libraries in search order")
    args = parser.parse_args()
    print(json.dumps(compare(args.lean, args.libraries), indent=2, sort_keys=True))
