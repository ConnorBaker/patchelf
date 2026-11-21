"""Compare DEBUG and NODEFLIB on the original MIPS package, in both argv orders."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

FIXTURES = "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/"
DIGESTS = {
    "lean": "bb17d1bd02e653a6caa6106197c9ddcf021d43c315b1ec4ea04479f954cb6298",
    "upstream": "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261",
}


def interpret(data):
    def word(offset):
        return struct.unpack_from("<I", data, offset)[0]

    def half(offset):
        return struct.unpack_from("<H", data, offset)[0]

    ph = (word(28) + i * half(42) for i in range(half(44)))
    sh = (word(32) + i * half(46) for i in range(half(48)))
    dynamic, = (h for h in ph if word(h) == 2)
    section, = (h for h in sh if word(h + 4) == 6)
    coordinate = (word(dynamic + 4), word(dynamic + 8), word(dynamic + 16))
    assert coordinate == (word(section + 16), word(section + 12), word(section + 20))
    offset, address, size = coordinate
    active = []
    referents = []
    for index, (tag, value) in enumerate(struct.iter_unpack("<II", data[offset:offset + size])):
        if not tag:
            break
        if tag == 0x70000035:
            referents.append((address + 8 * index + value) % 2**32)
        active.append((tag, value))
    else:
        raise ValueError("DYNAMIC table has no terminator")
    return {
        "tags": [tag for tag, _ in active],
        "debug": [value for tag, value in active if tag == 21],
        "flags1": [value for tag, value in active if tag == 0x6ffffffb],
        "debuggerReferents": referents,
    }


def compare(editors, directory):
    results = {}
    flags = ["--add-debug-tag", "--no-default-lib"]
    for name in ["source", "libfoo", "libbar"]:
        original = gzip.decompress(subprocess.check_output(["git", "show", FIXTURES + name + ".gz"]))
        source = directory / name
        source.write_bytes(original)
        before = interpret(original)
        assert before["flags1"] == []
        results[name] = {"source": before}
        for label, binary in editors.items():
            digests = []
            for order in (flags, list(reversed(flags))):
                output = directory / "modified"
                output.unlink(missing_ok=True)
                subprocess.run([binary, *order, "--output", output, source], check=True)
                data = output.read_bytes()
                after = interpret(data)
                digests.append(hashlib.sha256(data).hexdigest())
                assert source.read_bytes() == original
                assert after["debug"] == [0] and after["flags1"] == [0x800]
                assert after["debuggerReferents"] == before["debuggerReferents"]
                old = [t for t in before["tags"] if t != 21]
                assert [t for t in after["tags"] if t not in (21, 0x6ffffffb)] == old
            assert digests[0] == digests[1]
            results[name][label] = {**after, "fileSha256": digests[0]}
        assert results[name]["upstream"]["tags"] != results[name]["lean"]["tags"]
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in DIGESTS:
        parser.add_argument("--" + label, type=Path, required=True)
    editors = {k: v.resolve() for k, v in vars(parser.parse_args()).items()}
    for label, binary in editors.items():
        with binary.open("rb") as handle:
            assert hashlib.file_digest(handle, "sha256").hexdigest() == DIGESTS[label]
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(compare(editors, Path(scratch)), indent=2))
