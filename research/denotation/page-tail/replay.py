"""Run with a selected executable or its compressed custody copy on AArch64 Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
from struct import pack_into, unpack_from
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SELECTED = "399cf648cddfae5bc766241c4f680c25f5f1d3d39f33af5f621c94f3f891a5b6"


def assemble(directory):
    obj = directory / "probe.o"
    exe = directory / "probe"
    subprocess.run(["as", "-o", obj, HERE / "probe.s"], check=True)
    subprocess.run(["ld", "--build-id=none", "-T", HERE / "layout.ld", "-o", exe, obj], check=True)
    body = exe.read_bytes()
    phoff = unpack_from("<Q", body, 32)[0]
    row = unpack_from("<IIQQQQQQ", body, phoff)
    assert row[:7] == (1, 5, 0, 0x400000, 0x400000, 136, 2049)
    assert len(body) < 2048
    return body.ljust(2048, b"\0"), phoff


def observe(editor, directory):
    base, phoff = assemble(directory)
    rows = []
    for flags in (5, 7):
        for name, suffix in [("before", b""), ("sampled", bytes([53])), ("neighbor", bytes([0, 53]))]:
            data = bytearray(base + suffix)
            pack_into("<I", data, phoff + 4, flags)
            path = directory / f"sample-{flags}-{name}"
            path.write_bytes(data)
            path.chmod(0o700)
            valid = subprocess.run([editor, "validate", path], capture_output=True)
            value = subprocess.run([path]).returncode
            assert valid.returncode == 0, valid.stderr
            assert value == (53 if flags == 5 and name == "sampled" else 0)
            rows.append(dict(flags=flags, placement=name, bytes=len(data),
                             sha256=hashlib.sha256(data).hexdigest(),
                             validate=valid.returncode, process_exit=value))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    args = parser.parse_args()
    assert platform.machine() == "aarch64" and platform.system() == "Linux"
    with tempfile.TemporaryDirectory(prefix="patchelf-page-tail-") as name:
        directory = Path(name)
        editor = args.editor.resolve()
        if editor.suffix == ".zst":
            destination = directory / "patchelf"
            with destination.open("wb") as stream:
                subprocess.run(["zstd", "-dc", editor], stdout=stream, check=True)
            destination.chmod(0o700)
            editor = destination
        with editor.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == SELECTED
        results = observe(editor, directory)
    print(json.dumps(dict(editor_sha256=SELECTED, kernel=platform.release(),
                          machine=platform.machine(), page_bytes=os.sysconf("SC_PAGESIZE"),
                          cases=results), indent=2))


if __name__ == "__main__":
    main()
