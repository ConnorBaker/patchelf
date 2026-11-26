"""Dependency replacement, the NixOS cache, and an independently watched operand."""
import argparse
import re
import runpy
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from needed_version import upstream
from needed_wire import ENV, MID, NEW, OLD, ORDER, THEORY, fixture, live, run, tags
from replacement_command import COMMAND
from table_extent import READERS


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


def relative_reader(editor, probe, cached, descriptor, require_success):
    raw = cached.read_bytes()
    ps, ss = READERS["rows"](raw)
    fields, _, _, _, _, pool = READERS["roots"](raw, ps, ss)
    pool_va, = [value for tag, value, _ in fields if tag == 5]
    index = next(value for tag, value, _ in fields if tag == 1)
    assert pool[index:index + len(OLD) + 1] == OLD + b"\0" and NEW + b"\0" in pool
    machine, = struct.unpack_from("<H", raw, 18)
    relative = {62: 8, 183: 1027}.get(machine)
    watched_va = int(re.search(rb"^(\w+)\s+\w\s+watched_index$", run("nm", "-n", cached).stdout, re.M)[1], 16)
    slots = [pos for _, s in ss if s[1] == 4 for pos in range(s[4], s[4] + s[5], 24)
             if struct.unpack_from("<QQ", raw, pos + 8) == (relative, watched_va)]
    if not slots and machine != 183:
        print("RELATIVE reader skipped: this linked fixture has no supported relocation to watched_index")
        return
    slot, = slots
    # The same GOT word now points to 'o' (changed by an in-place rename), or the neighboring 'b'.
    for byte in (3, 2):
        entered = bytearray(raw)
        struct.pack_into("<Q", entered, slot + 16, pool_va + index + byte)
        src, out = cached.with_name(f"relative-{byte}.so"), cached.with_name("relative-out.so")
        src.write_bytes(entered)
        assert observations(probe, src) == (ORDER, (31, OLD[byte]), [descriptor], [descriptor])
        out.write_bytes(b"prior publication")
        edit = subprocess.run([editor, "--replace-needed", OLD, NEW, "--output", out, src], env=ENV, capture_output=True)
        assert src.read_bytes() == entered and not edit.stdout
        if edit.returncode:
            assert edit.returncode == 1 and out.read_bytes() == b"prior publication" and not require_success, edit.stderr
            continue
        rows, calls, named, mapped = observations(probe, out)
        final = out.read_bytes()
        after = READERS["roots"](final, *READERS["rows"](final))[0]
        indices = [value for tag, value, _ in after if tag == 1]
        print("RELATIVE", hex(pool_va + index + byte), "indices", indices, "calls", calls)
        assert rows == [NEW, MID, NEW] and calls == (79, OLD[byte]) and not named and not mapped


def check(work, reference, editor, require_success, check_source=False):
    root, src, *_ = fixture(work, "A")
    (root / "old.so").write_bytes((root / "libnew.so").read_bytes())
    assert b"No version information found" in run("readelf", "-V", src).stdout
    probe = observer(work)
    cached = root / "cached.so"
    run(reference, "--build-resolution-cache", "--output", cached, src)
    if check_source:
        with TemporaryDirectory(prefix="gnu-note-", dir=work) as directory:
            tagged, original, *_ = fixture(Path(directory), "A", build_id="sha1")
            output = tagged / "edited.so"
            notes = run("readelf", "-nW", original).stdout
            assert b".note.gnu.build-id" in notes and b"Build ID:" in notes
            subprocess.run(["lake", "env", "lean", "--run", "tests/CachedReplacementSource.lean",
                            "--unmarked", original, OLD, NEW], cwd=THEORY, check=True)
            run(editor, "--replace-needed", OLD, NEW, "--output", output, original)
            assert run("readelf", "-nW", output).stdout == notes
            assert live(original) == (31, 42) and live(output) == (79, 42)
            print("GNU build ID retained across original-certified provider switch 31 -> 79")
        for target in (NEW, b"old.so"):
            subprocess.run(["lake", "env", "lean", "--run", "tests/CachedReplacementSource.lean",
                            cached, OLD, target], cwd=THEORY, check=True)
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
    relative_reader(editor, probe, cached, descriptor, require_success)
    assert not errors, "; ".join(errors)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--editor", type=Path, default=COMMAND)
    args.add_argument("--upstream", type=Path, help="prebuilt pinned upstream editor")
    args.add_argument("--require-success", action="store_true", help="require publication for both changed requests")
    args.add_argument("--check-source", action="store_true",
                      help="check the current theory's original-file witnesses on the cached input")
    options = args.parse_args()
    with TemporaryDirectory(prefix="elf-needed-cache-") as tmp:
        work = Path(tmp)
        check(work, options.upstream or upstream(work), options.editor, options.require_success, options.check_source)
