"""Observe every cut of one active path row in a fixed AArch64 ELF64 image."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def read_objects(file):
    # Reopening a previous pathname in one process could reuse a loaded DSO.
    read = (
        "import ctypes, json, sys\n"
        "lib = ctypes.CDLL(sys.argv[1])\n"
        "print(json.dumps([ctypes.c_ubyte.in_dll(lib, name).value "
        "for name in ('_start', 'sampled')]))\n"
    )
    result = subprocess.run([sys.executable, "-c", read, file], text=True,
                            check=True, capture_output=True)
    return json.loads(result.stdout)


def observe(file, image):
    file.write_bytes(image)
    file.chmod(0o751)
    return [subprocess.run([file]).returncode, *read_objects(file)]


def table(image):
    assert image[:6] == b"\x7fELF\x02\x01"
    assert struct.unpack_from("<H", image, 18)[0] == 183
    start = struct.unpack_from("<Q", image, 32)[0]
    size, count = struct.unpack_from("<HH", image, 54)
    programs = [struct.unpack_from("<II6Q", image, start + i * size) for i in range(count)]
    dynamic, = [p for p in programs if p[0] == 2]
    rows = []
    for pos in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        row = image[pos:pos + 16]
        assert len(row) == 16
        if int.from_bytes(row[:8], "little") == 0:
            return dynamic[2], rows
        rows.append(row)
    raise ValueError("missing backed DYNAMIC terminator")


def all_cuts(original, selected):
    start, rows = table(selected)
    path_index, = [i for i, row in enumerate(rows) if int.from_bytes(row[:8], "little") in (15, 29)]
    retained = rows[:path_index] + rows[path_index + 1:]
    values = []
    with tempfile.TemporaryDirectory(prefix="patchelf-fixed-cuts-") as d:
        file = Path(d) / "lib.so"
        expected = observe(file, original)
        for i in range(len(retained) + 1):
            candidate = bytearray(selected)
            new = retained[:i] + [rows[path_index]] + retained[i:]
            candidate[start:start + 16 * len(new)] = b"".join(new)
            values.append(observe(file, candidate))
    return {"originalSHA256": hashlib.sha256(original).hexdigest(),
            "selectedSHA256": hashlib.sha256(selected).hexdigest(),
            "originalReadings": expected, "selectedCut": path_index,
            "observationsByCut": values,
            "matchingCuts": [i for i, value in enumerate(values) if value == expected]}


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("in_place_source", type=Path)
    args.add_argument("in_place_output", type=Path)
    args.add_argument("trailing_source", type=Path)
    args.add_argument("trailing_output", type=Path)
    opts = args.parse_args()
    print(json.dumps({
        "readings": ["Linux main exit", "glibc _start byte", "glibc sampled byte"],
        "inPlace": all_cuts(opts.in_place_source.read_bytes(), opts.in_place_output.read_bytes()),
        "trailing": all_cuts(opts.trailing_source.read_bytes(), opts.trailing_output.read_bytes())
    }, indent=2))
