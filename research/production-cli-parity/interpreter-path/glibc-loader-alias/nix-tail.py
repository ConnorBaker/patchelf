"""Register shortened interpreter outputs and read one original byte from a native program."""
import argparse
import errno
import json
import os
from pathlib import Path
import platform
import runpy
import struct
import subprocess
import tempfile

from replay import interp, named_interp

HERE = Path(__file__).resolve().parent
registrar = runpy.run_path(str(HERE.parents[2]/"production-resolution-cache/residual-nix.py"))["registrar"]
GUEST = """#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    printf("%u\\n", *(const volatile unsigned char *)(uintptr_t)strtoul(argv[1], 0, 0));
    return 0;
}
"""


def kernel_missing(file, va):
    try:
        subprocess.run([file, hex(va)], capture_output=True, check=True)
    except FileNotFoundError as e:
        assert e.errno == errno.ENOENT
    else:
        raise AssertionError(f"{file.name} started without its selected loader")


def exercise(work, upstream, broader, lean_check):
    system = Path("/bin/sh").read_bytes()
    _, at, _, width = interp(system)
    loader = Path(os.fsdecode(system[at:at+width-1])).resolve(strict=True)
    a, b = work/"host-A", work/"B"
    a.symlink_to(loader)
    b.symlink_to(loader)
    provider = work/"loader-provider"
    provider.mkdir()
    (provider/"ld").symlink_to(a)
    root = work/"private"
    # The registered original store object contains only a symlink to our removable loader.
    key, register = registrar(root, provider)
    old = root/"store"/(key.decode()+"-"+provider.name)/"ld"
    assert old.resolve(strict=True) == loader
    new = os.fsencode(b)
    original = work/"original"
    subprocess.run(["cc", "-no-pie", "-Wl,--dynamic-linker="+str(old), "-x", "c", "-", "-o", original],
                   input=GUEST.encode(), check=True)
    data = original.read_bytes()
    _, pos, va, size = interp(data)
    sh, original_name = named_interp(data)
    assert data.count(key) == 1 and original_name == os.fsencode(old)+b"\0"
    assert original_name == data[pos:pos+size]
    index = original_name.index(key)
    assert len(new)+1 <= index
    watched = va + index + 1
    expected = key[1]
    def observe(file):
        return int(subprocess.check_output([file, hex(watched)]))
    def put(name, image):
        file = work/name
        file.write_bytes(image)
        file.chmod(0o755)
        return file
    # Independent representative of the named count and two kernel terminators.
    image = bytearray(data)
    image[pos:pos+len(new)+1] = new+b"\0"
    struct.pack_into("<Q", image, sh+32, len(new)+1)
    shorter = put("independent", image)
    assert interp(image) == interp(data) and image[pos+size-1] == 0
    assert named_interp(image)[1] == new+b"\0"
    if lean_check:
        actual = work/"from-lean"
        checked = subprocess.run(["lean", "--run", lean_check, original, b, actual, str(pos+index+1)],
                                 capture_output=True, text=True, check=True)
        assert actual.read_bytes() == shorter.read_bytes()
    image[pos+index] = ord("X")
    retired = put("one-byte-retirement", image)
    def set_path(editor, src, name):
        out = work/name
        p = subprocess.run([editor, "--set-interpreter", b, "--output", out, src], capture_output=True)
        return (out if p.returncode == 0 else None, p)
    ordinary, first = set_path(upstream, original, "upstream")
    assert first.returncode == 0
    again, repeat = set_path(upstream, shorter, "upstream-repeat")
    assert repeat.returncode == 0
    files = [original, shorter, retired, ordinary, again]
    result = {}
    for file in files:
        name = named_interp(file.read_bytes())[1]
        assert name == (os.fsencode(old) if file == original else new)+b"\0"
        row = {"PT_INTERP": interp(file.read_bytes())[3], "section": len(name),
               "watched": observe(file), "registered": register(file)}
        result[file.name] = row
    assert result[original.name]["registered"] and result[shorter.name]["registered"]
    assert all(result[f.name]["watched"] == expected for f in [original, shorter, retired])
    assert not result[retired.name]["registered"] and not register(shorter, admit=False)
    assert again.read_bytes() == shorter.read_bytes()
    assert not result[ordinary.name]["registered"] and result[ordinary.name]["watched"] == ord("Z")
    assert key not in retired.read_bytes() and key not in ordinary.read_bytes()
    assert interp(ordinary.read_bytes())[3] == len(new)+1
    if lean_check:
        result["lean-source"] = {"whole_file_equal": True, "source_and_repeat": checked.stdout.strip()}
    if broader:
        out, proc = set_path(broader, shorter, "broader-repeat")
        result["broader-repeat"] = {"status": proc.returncode, "message": os.fsdecode(proc.stderr).strip()}
        if out:
            result["broader-repeat"].update(watched=observe(out), registered=register(out))
    b.unlink()
    assert observe(original) == expected
    for f in files[1:]:
        kernel_missing(f, watched)
    b.symlink_to(loader)
    a.unlink()
    kernel_missing(original, watched)
    for f in files[1:]:
        assert observe(f) == result[f.name]["watched"]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", required=True, type=Path)
    parser.add_argument("--broader", type=Path)
    parser.add_argument("--lean-check", type=Path, help="strict-shorter/program-extent/Check.lean with Retained on LEAN_PATH")
    args = parser.parse_args()
    assert platform.system() == "Linux"
    with tempfile.TemporaryDirectory(prefix="patchelf-interp-nix-") as tmp:
        print(json.dumps(exercise(Path(tmp), args.upstream.resolve(), args.broader and args.broader.resolve(),
                                  args.lean_check and args.lean_check.resolve()), indent=2))
