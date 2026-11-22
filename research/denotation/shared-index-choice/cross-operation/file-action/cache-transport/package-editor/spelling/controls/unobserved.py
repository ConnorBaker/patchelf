"""Distinguish preserving nonzero pool bytes from preserving enrolled consumers."""
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GRID = runpy.run_path(str(HERE.parent / "overlap.py"))
BASE = GRID["PARENT"]


def run(lean):
    repo = Path(subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with TemporaryDirectory(prefix="patchelf-spelling-policy-") as scratch:
        directory = Path(scratch)
        BASE["fixtures"](repo, directory)
        source, proposal, destination = (directory / n for n in ("strict", "proposed", "actual"))
        data = bytearray(source.read_bytes())
        _, sections, labels = BASE["CACHE"]["sections"](data)
        pool = sections[sections[labels.index(b".dynamic")][6]]
        pos = pool[4] + 456
        name = GRID["NAME"] + bytes(1)
        assert data[pos:pos + len(name)] == bytes(len(name)) and name[4] == ord("t")
        data[pos + 4] = ord("Y")
        original = bytes(data)
        source.write_bytes(original)
        BASE["loader"](source)
        data[pos:pos + len(name)] = name
        struct.pack_into("<Q", data, GRID["NEEDED"], 456)
        proposal.write_bytes(data)
        BASE["loader"](proposal)
        assert GRID["retained"](original) == GRID["retained"](data)
        destination.write_bytes(b"sentinel")
        cmd = subprocess.run(
            [lean, "--run", HERE.parents[3] / "FileRun.lean", "25:47", "25:50", "--",
             *GRID["REPLACEMENTS"], "--output", destination, source], capture_output=True, text=True)
        assert cmd.returncode == 1 and cmd.stderr.strip() == "patchelf: string table index out of bounds"
        assert destination.read_bytes() == b"sentinel" and not cmd.stdout and source.read_bytes() == original
        checked = subprocess.check_output(
            [lean, "-DwarningAsError=true", "--run", HERE / "UnobservedByte.lean", source, proposal], text=True)
        result = dict(source=BASE["digest"](original), proposal=BASE["digest"](data),
                      raw_file_offset=pos + 4, raw_byte=[original[pos + 4], data[pos + 4]],
                      native=[11, 11], ordinary_exit=cmd.returncode, stderr=cmd.stderr.strip(),
                      source_and_final_checks=checked.strip())
        print(json.dumps(result))


if __name__ == "__main__":
    run(sys.argv[1])
