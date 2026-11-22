"""Read the same two named local objects after upstream path and dependency edits."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from native import digest, fixtures

NAMES = [b"__do_global_dtors_aux_fini_array_entry", b"__frame_dummy_init_array_entry"]


def watched(file):
    data = file.read_bytes()
    shoff, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * 64) for i in range(count)]
    table, = [s for s in sections if s[1] == 2]
    names = sections[table[6]]
    strings = data[names[4]:names[4] + names[5]]
    rows = {}
    for i in range(table[5] // table[9]):
        name, info, _, owner, address, size = struct.unpack_from("<IBBHQQ", data, table[4] + i * table[9])
        key = strings[name:strings.index(0, name)]
        if key in NAMES:
            assert key not in rows and info % 16 == 1 and size == 1
            sec = sections[owner]
            assert sec[3] <= address < sec[3] + sec[5]
            position = sec[4] + address - sec[3]
            rows[key] = (i, owner, address, position, data[position])
    return [rows[key] for key in NAMES]


def main(editor):
    assert digest(editor.read_bytes()) == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                                        cwd=Path(__file__).resolve().parent, text=True).strip())
    with tempfile.TemporaryDirectory(prefix="patchelf-upstream-objects-") as tmp:
        root = Path(tmp)
        fixtures(repo, root)
        for kind in ["watch", "strict"]:
            original = root / kind
            assert [r[-1] for r in watched(original)] == [200, 200]
            for label, args, expected in [
                ("add", ["--add-rpath", "x"], [32, 200]),
                ("replace", ["--replace-needed", "libboth.so", "libboth.so:x",
                             "--replace-needed", "libother.so", "libother.so:x"], [200, 32]),
            ]:
                output = root / (kind + "." + label)
                subprocess.run([editor, *args, "--output", output, original], check=True)
                rows = watched(output)
                assert [r[-1] for r in rows] == expected
                print(json.dumps([kind, label, digest(output.read_bytes()), rows]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    main(parser.parse_args().upstream.resolve())
