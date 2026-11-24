"""Run on a configured upstream tests/main and libfoo.so (little-endian GNU ELF)."""
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(editor, main, provider, work):
    directory = work / "providers"
    directory.mkdir()
    lib = directory / "libfoo.so"
    shutil.copyfile(provider, lib)

    def command(*args, check=True):
        return subprocess.run(args, cwd=work, check=check, capture_output=True)

    def descriptor(file):
        note = work / "note"
        command("objcopy", "--dump-section", f".note.nixos.ldcache={note}",
                file, work / "objcopy-output")
        data = note.read_bytes()
        name_size, desc_size, _ = struct.unpack_from("<III", data)
        assert data[12:12 + name_size] == b"NixOS\0"
        start = 12 + (name_size + 3) // 4 * 4
        assert start + desc_size <= len(data)
        fields = data[start:start + desc_size].split(b"\0")
        return fields[fields.index(b"libfoo.so") + 1]

    # The note is built from the state reached after path/dependency edits.
    compound = work / "compound"
    shutil.copy2(main, compound)
    alias = directory / "libfresh.so"
    shutil.copyfile(lib, alias)
    command(editor, "--build-resolution-cache", "--replace-needed", "libfoo.so", alias.name,
            "--set-rpath", str(directory), compound)
    data = command("readelf", "-p", ".note.nixos.ldcache", compound).stdout
    assert b"=" + bytes(alias) in data and b"libfoo.so" not in data
    assert alias.name.encode() in command(editor, "--print-needed", compound).stdout.splitlines()
    # This observable refusal is determined by the flags even on a valid source.
    before = compound.read_bytes()
    conflict = command(editor, "--force-rpath", "--build-resolution-cache", compound, check=False)
    assert conflict.returncode and b"cannot be combined" in conflict.stderr and compound.read_bytes() == before

    exact = b"=" + bytes(lib)
    for name, path, expected in [("leading", f":{directory}", b"?:" + exact),
                                 ("trailing", f"{directory}:", exact + b":?")]:
        file = work / name
        shutil.copy2(main, file)
        command(editor, "--set-rpath", path, file)
        command(editor, "--build-resolution-cache", file)
        assert descriptor(file) == expected
        cached = file.read_bytes()
        command(editor, "--build-resolution-cache", file)
        assert cached == file.read_bytes()
        hidden = work / "hidden"
        lib.rename(hidden)
        stale = command(editor, "--build-resolution-cache", file, check=False)
        assert stale.returncode and b"already present" in stale.stderr and cached == file.read_bytes()
        hidden.rename(lib)
        command(editor, "--remove-needed", "libfoo.so", file)
        assert b".note.nixos.ldcache" not in command("readelf", "-SW", file).stdout
        assert b"libfoo.so" not in command(editor, "--print-needed", file).stdout.splitlines()
        print(name, expected.replace(bytes(directory), b"<lib>").decode(),
              "identical rebuild, stale refusal, dependency and named note removed")


if __name__ == "__main__":
    tool, source, library = map(Path, sys.argv[1:])
    with TemporaryDirectory() as temp:
        check(tool.resolve(), source.resolve(), library.resolve(), Path(temp))
