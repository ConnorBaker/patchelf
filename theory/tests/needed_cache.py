"""Dependency replacement, the NixOS cache, and an independently watched operand."""
import argparse
import re
import runpy
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from needed_version import upstream
from needed_wire import ENV, MID, NEW, OLD, ORDER, THEORY, fixture, run, tags
from replacement_command import COMMAND


def observer(work):
    notes = runpy.run_path(str(THEORY.parent / "editor/tests/resolution_note.py"))["NOTES"]
    main = r"""
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h || !dl_iterate_phdr(notes, argv[1])) return 2;
    int (*call)(void) = dlsym(h, "call"), (*watched)(void) = dlsym(h, "watched");
    if (!call || !watched) return 3;
    printf("%d %d\n", call(), watched());
}
"""
    file = work / "observer"
    run("cc", "-x", "c", "-", "-ldl", "-o", file, input=(notes + main).encode())
    return file


def observations(probe, file):
    listing = run("readelf", "-SW", file).stdout
    raw = file.read_bytes()
    named = []
    for offset, size in re.findall(rb"\] +\.note\.nixos\.ldcache +NOTE +\w+ +(\w+) +(\w+)", listing):
        start = int(offset, 16)
        record = raw[start:start + int(size, 16)]
        namesz, descsz, kind = struct.unpack_from("<III", record)
        assert (namesz, kind, record[12:18]) == (6, 0x63a86cb6, b"NixOS\0")
        assert 20 + descsz <= len(record)
        named.append(record[20:20 + descsz])
    *notes, result = run(probe, file).stdout.decode().splitlines()
    assert all(line.startswith("cache ") for line in notes)
    mapped = [bytes.fromhex(line[6:]) for line in notes]
    return tags(file)[0], tuple(map(int, result.split())), named, mapped


def check(work, reference, editor, require_success):
    root, src, *_ = fixture(work, "A")
    (root / "old.so").write_bytes((root / "libnew.so").read_bytes())
    assert b"No version information found" in run("readelf", "-V", src).stdout
    probe = observer(work)
    cached = root / "cached.so"
    run(reference, "--build-resolution-cache", "--output", cached, src)
    before = cached.read_bytes()
    original, (provider, watched), named, mapped = observations(probe, cached)
    descriptor = b"libmid.so\0?$ORIGIN\0libold.so\0?$ORIGIN:?$ORIGIN\0\0"
    assert (original, provider, named, mapped) == (ORDER, 31, [descriptor], [descriptor])
    errors = []
    for label, tool in [("upstream", reference), ("editor", editor)]:
        for case, old, new in [("absent", b"absent.so", NEW), ("identity", OLD, OLD),
                               ("replace", OLD, NEW), ("suffix", OLD, b"old.so")]:
            subject = root / f"{label}-{case}.so"
            out = root / f"{label}-{case}-out.so"
            subject.write_bytes(before)
            out.write_bytes(b"prior publication")
            cmd = [tool, "--replace-needed", old, new, "--output", out, subject]
            edit = subprocess.run(cmd, env=ENV, capture_output=True)
            assert subject.read_bytes() == before and not edit.stdout
            if edit.returncode:
                assert edit.returncode == 1 and out.read_bytes() == b"prior publication", edit.stderr
                assert label == "editor" and case in ("replace", "suffix"), (cmd, edit.stderr)
                print(label, case, "refused, destination preserved")
                if require_success:
                    errors.append(f"{case} refused")
                continue
            rows, calls, named, mapped = observations(probe, out)
            if case in ("absent", "identity"):
                assert out.read_bytes() == before
                assert (rows, calls, named, mapped) == (ORDER, (31, watched), [descriptor], [descriptor])
                print(label, case, "byte-identical")
                continue
            assert rows == [new, MID, new] and calls[0] == 79
            print(label, case, "calls", calls, "named", named, "mapped", mapped)
            if label == "upstream":
                expected = [descriptor] if case == "suffix" else []
                assert named == mapped == expected
            elif named or mapped or calls[1] != watched:
                errors.append(f"{case} published with named={named}, mapped={mapped}, watched={calls[1]}")
    assert not errors, "; ".join(errors)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--editor", type=Path, default=COMMAND)
    args.add_argument("--upstream", type=Path, help="prebuilt pinned upstream editor")
    args.add_argument("--require-success", action="store_true", help="require publication for both changed requests")
    options = args.parse_args()
    with TemporaryDirectory(prefix="elf-needed-cache-") as tmp:
        work = Path(tmp)
        check(work, options.upstream or upstream(work), options.editor, options.require_success)
