"""Test the warning on the upstream ELF64 little-endian no-rpath fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sections(data):
    base, = struct.unpack_from("<Q", data, 40)
    stride, count = struct.unpack_from("<HH", data, 58)
    for index in range(count):
        offset = base + index * stride
        yield offset, struct.unpack_from("<IIQQQQIIQQ", data, offset)


def symbols_at(data, index):
    refs = []
    for table_index, (_, header) in enumerate(sections(data)):
        if header[1] in (2, 11):
            assert header[9] == 24
            for row, pos in enumerate(range(header[4], header[4] + header[5], 24)):
                shndx, = struct.unpack_from("<H", data, pos + 6)
                if shndx == index:
                    refs.append((table_index, row, data[pos:pos + 24]))
    return refs


def fixtures(original):
    assert original[:6] == b"\x7fELF\x02\x01"
    headers = list(sections(original))
    owner_pos = headers[1][0]
    names_index, = struct.unpack_from("<H", original, 62)
    names = headers[names_index][1]
    assert original[names[4] + names[5] - 1] == 0

    def renamed(name):
        source = bytearray(original)
        struct.pack_into("<I", source, owner_pos, name)
        return bytes(source)

    unnamed = renamed(0)
    (table, row, _), = symbols_at(unnamed, 1)
    unreferenced = bytearray(unnamed)
    struct.pack_into("<H", unreferenced, headers[table][1][4] + 24 * row + 6, 0xfff1)
    return {"normal": original, "unnamed": unnamed,
            "nonzero-empty": renamed(names[5] - 1), "unreferenced": bytes(unreferenced)}


def check(args, label, source, work):
    inp = work / "input"
    out = work / "out"
    inp.write_bytes(source)
    out.write_bytes(b"sentinel")
    changed = subprocess.run([args.cli, "--set-rpath", "/x", "--output", out, inp],
                             check=True, capture_output=True)
    result = out.read_bytes()
    positive = label in ("unnamed", "nonzero-empty")
    expect = b"warning: symbol table entry refers to an unnamed section (index 1); section reference preserved"
    assert changed.stderr.splitlines() == ([expect] if args.warns and positive else [])
    assert subprocess.check_output([args.oracle, "--print-rpath", out]) == b"/x\n"
    if positive:
        assert symbols_at(result, 1) == symbols_at(source, 1)
        assert list(sections(result))[1][1] == list(sections(source))[1][1]
    repeat = subprocess.run([args.cli, "--set-rpath", "/x", out], capture_output=True, check=True)
    query = subprocess.run([args.cli, "--print-rpath", out], capture_output=True, check=True)
    assert not repeat.stderr and not query.stderr and query.stdout == b"/x\n"
    assert out.read_bytes() == result and inp.read_bytes() == source
    failed = subprocess.run([args.cli, "--set-rpath", "/x", "--output", work, inp], capture_output=True)
    assert failed.returncode != 0 and expect not in failed.stderr
    return {"source": digest(source), "result": digest(result), "stderr": changed.stderr.decode().strip(),
            "refs_before": len(symbols_at(source, 1)), "refs_after": len(symbols_at(result, 1)),
            "repeat_identity": True, "query": "/x", "destination_failure": failed.returncode}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cli", "oracle", "fixture"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--warns", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        results = {k: check(args, k, v, Path(directory)) for k, v in fixtures(args.fixture.read_bytes()).items()}
    print(json.dumps({"cli": digest(args.cli.read_bytes()), "oracle": digest(args.oracle.read_bytes()),
                      "cases": results}, indent=2))


if __name__ == "__main__":
    main()
