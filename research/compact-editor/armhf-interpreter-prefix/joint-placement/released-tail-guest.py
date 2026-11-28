"""Compare an ELF symbol name with an original file-offset reader of the same character."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
base = runpy.run_path(str(here/"separated-choice.py"))
interp, path = base["interp"], base["path"]


def inputs(work):
    root = base["prior"]["original"](work, 0, True).read_bytes()
    for offset in (7625, 7626):
        raw = bytearray(root)
        # O32 main tail-calls the observer in space freed by bypassing normal finalization.
        assert struct.unpack_from("<I", raw, 0x510) == (0x3c080040,)
        struct.pack_into("<2I", raw, 0x510, 0x08000000 | (0x4005a0 >> 2), 0)
        # open(argv[0], O_RDONLY); lseek(fd, offset, SEEK_SET); read(fd, sp, 1); _exit(*sp).
        words = [0x8ca40000, 0x00002825, 0x24020fa5, 0xc, 0x00402025, 0x24050000 | offset,
                 0x00003025, 0x24020fb3, 0xc, 0x03a02825, 0x24060001, 0x24020fa3,
                 0xc, 0x93a40000, 0x24020fa1, 0xc]
        struct.pack_into("<16I", raw, 0x5a0, *words)
        file = work/f"reader-{offset}"
        file.write_bytes(raw)
        yield offset, file


def symbols(file):
    raw, _, _, _, _, _, rows = base["sections"]["table"](file)
    ordinal, strings = rows[".strtab"]
    table = rows[".symtab"][1]
    assert table[6] == ordinal
    names = raw[strings[4]:strings[4]+strings[5]]
    assert names[5:16] == b"crtstuff.c\0"
    assert all(struct.unpack_from("<I", raw, table[4]+i*table[9]) == (5,) for i in (41, 49))
    assert subprocess.check_output(["readelf", "-sW", file]).count(b"crtstuff.c") == 2
    return strings[4], names, rows[".interp"][1][4]


def replay(work, candidate, probe, upstream, kit):
    root = work/"root"
    private = root/"foo"
    private.mkdir(parents=True)
    for name in ("/lib/ld.so.1", interp):
        target = root/name[1:]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(kit/"ld.so.1")
    (private/"libc.so.6").symlink_to(kit/"libc.so.6")
    query = ["--print-interpreter", "--print-rpath", "--print-needed"]

    def guest(file, expected, original=False):
        file.chmod(0o755)
        for binding in ([], ["-E", "LD_BIND_NOW=1"]):
            search = ["-E", "LD_LIBRARY_PATH=/foo"] if original else []
            p = subprocess.run([kit/"qemu-mipsel", "-L", root, "-U", "LD_LIBRARY_PATH", "-U", "LD_BIND_NOW",
                                *binding, *search, file], capture_output=True, timeout=30)
            assert p.returncode == expected, (file, p.returncode, p.stderr)
            assert b"libc-priv.so.6: cannot open" in p.stderr if expected == 127 else not p.stderr

    for offset, src in inputs(work):
        old = src.read_bytes()[offset]
        assert old == (116 if offset == 7625 else 117)
        prior, names, _ = symbols(src)
        assert prior == 7616 and len(names) == 586
        guest(src, old, original=True)
        bare, held = work/"bare", work/"held"
        subprocess.run([candidate, "--set-interpreter", interp, "--set-rpath", path, "--output", bare, src], check=True)
        subprocess.run([probe, src, path, interp, str(offset), held], check=True)
        for file, origin, value in [(bare, 7616, 117), (held, 7626 if old == 116 else 7616, old)]:
            assert symbols(file) == (8591, names, origin) and file.stat().st_size == 9177
            assert not base["prior"]["conflicts"](file)
            assert file.read_bytes()[offset] == value
            assert subprocess.check_output([upstream, *query, file]).decode().splitlines() == [interp, path, "libc.so.6"]
            guest(file, value)
        # The subsequent tool can relocate the string table again. Compare with the same edit on the original.
        for start in (src, held):
            for flags in ([], ["--no-clobber-old-sections"]):
                renamed = work/"renamed"
                subprocess.run([upstream, *flags, "--replace-needed", "libc.so.6", "libc-priv.so.6",
                                "--output", renamed, start], check=True)
                assert symbols(renamed)[1] == names and renamed.read_bytes()[offset] == 0
                assert subprocess.check_output([upstream, "--print-needed", renamed]) == b"libc-priv.so.6\n"
                provider = private/"libc-priv.so.6"
                provider.symlink_to(kit/"libc.so.6")
                guest(renamed, 0, original=start == src)
                provider.unlink()
                guest(renamed, 127, original=start == src)
        print("offset", offset, "original/bare/held", old, 117, old, "on upstream rename", 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("candidate", "probe", "upstream", "kit"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-released-read-") as tmp:
        replay(Path(tmp), *(getattr(args, n).resolve() for n in ("candidate", "probe", "upstream", "kit")))
