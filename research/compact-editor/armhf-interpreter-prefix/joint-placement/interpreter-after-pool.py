"""Reopen three official files in both edit orders and build the small MIPSel alternative."""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import shutil
import signal
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXTURES = ROOT / "tests/no-rpath-prebuild"
sys.path.insert(0, str(ROOT / "theory/tests"))
from needed_version import upstream
from needed_wire import ENV, run, tags

sections = runpy.run_path(str(HERE / "symbol-relocations.py"))
reading = runpy.run_path(str(HERE / "section-symbols.py"))["reading"]
INTERP = b"/lib/ld-linux-aarch64.so.1"
RUNPATH = b"/foo:/bar:/xxxxxxxxxxxxxxx"
OLD, NEW = b"libc.so.6", b"libc.so.7"


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def after_pool(first, output):
    data, width, endian, shoff, shent, _, rows = sections["table"](first)
    assert (width, endian) == (4, "<")
    ordinal, interp = rows[".interp"]
    tail_ordinal, tail = max(rows.values(), key=lambda item: item[1][4])
    pool = rows[".dynstr"][1]
    start = pool[4] + pool[5]
    assert (tail_ordinal, tail[4], tail[8]) == (rows[".strtab"][0], start, 1)
    assert start + tail[5] == len(data)
    phoff = struct.unpack_from("<I", data, 28)[0]
    phent, count = struct.unpack_from("<HH", data, 42)
    assert (phoff, phent, count) == (52, 32, 9)
    programs = [(pos, struct.unpack_from("<8I", data, pos)) for pos in range(phoff, phoff + phent * count, phent)]
    (loadpos, load), = [(pos, p) for pos, p in programs if p[0] == 1 and p[1] + p[4] == start]
    (progpos, prog), = [(pos, p) for pos, p in programs if p[0] == 3]
    assert load[4] == load[5] and load[6] == 5
    assert prog[1:3] == (interp[4], interp[3]) and prog[4:6] == (interp[5], interp[5])
    va, pa = (base + start - load[1] for base in load[2:4])
    _, symbol = sections["static_symbol"](data, width, endian, rows, ".interp")
    assert reading(first)[:2] == (interp[3], [interp[3]])
    raw = INTERP + b"\0"
    out = bytearray(data[:start] + raw + data[start:])
    struct.pack_into("<I", out, shoff + tail_ordinal * shent + 16, start + len(raw))
    struct.pack_into("<II", out, loadpos + 16, load[4] + len(raw), load[5] + len(raw))
    struct.pack_into("<III", out, shoff + ordinal * shent + 12, va, start, len(raw))
    struct.pack_into("<IIIII", out, progpos + 4, start, va, pa, len(raw), len(raw))
    struct.pack_into("<I", out, symbol, va)
    assert out[interp[4]:interp[4]+interp[5]] == data[interp[4]:interp[4]+interp[5]]
    output.write_bytes(out)
    output.chmod(first.stat().st_mode & 0o777)


def final_reads(reference, file, needed):
    argv = ["--print-interpreter", "--print-rpath", "--print-needed"]
    assert run(reference, *argv, file).stdout.splitlines() == [INTERP, RUNPATH, needed]
    assert tags(file)[0] == [needed]
    assert b"[Requesting program interpreter: " + INTERP + b"]" in run("readelf", "-lW", file).stdout
    addr, values, raw, _ = reading(file)
    assert values == [addr] and raw == INTERP + b"\0"


def borrowed_terminator(reference, tight, directory):
    data, _, endian, _, _, _, rows = sections["table"](tight)
    pos = rows[".interp"][1][4]
    phoff = struct.unpack_from(endian+"I", data, 28)[0]
    stride, count = struct.unpack_from(endian+"HH", data, 42)
    row, = (p for p in range(phoff, phoff+stride*count, stride)
            if struct.unpack_from(endian+"I", data, p)[0] == 3)
    assert data[pos+268] == ord("I") and data[pos+524] == 0

    def symbols(file):
        return sorted(line.split()[0] for line in run("nm", "--format=posix", file).stdout.splitlines())

    names = symbols(tight)
    assert names.count(b"_DYNAMIC") == 1 and b"_DYNAM" not in names
    for width, clear in [(269, False), (269, True), (525, False)]:
        out = directory / f"borrowed-{width}-{int(clear)}"
        raw = bytearray(data)
        struct.pack_into(endian+"II", raw, row+16, width, 13)
        if clear:
            raw[pos+width-1] = 0
        out.write_bytes(raw)
        expected = sorted(b"_DYNAM" if clear and s == b"_DYNAMIC" else s for s in names)
        renamed = out.with_suffix(".next")
        run(reference, "--replace-needed", OLD, NEW, "--output", renamed, out)
        for file, needed in [(out, OLD), (renamed, NEW)]:
            assert symbols(file) == expected
            assert run(reference, "--print-interpreter", "--print-rpath", "--print-needed", file).stdout.splitlines() == [INTERP, RUNPATH, needed]


def note_sources(directory):
    """Two original MIPSel files differ only in the file offset of one complete NOTE."""
    src = FIXTURES / "no-rpath-mipsel"
    data, _, endian, shoff, stride, _, rows = sections["table"](src)
    ordinal, old = rows[".comment"]
    base = bytearray(data)
    name = rows[".shstrtab"][1][4] + old[0]
    assert base[name:name+9] == b".comment\0"
    base[name:name+9] = b".note.id\0"
    phoff = struct.unpack_from(endian+"I", base, 28)[0]
    assert struct.unpack_from(endian+"I", base, phoff)[0] == 6
    assert struct.unpack_from(endian+"I", base, phoff+32)[0] == 3
    # PT_PHDR's flags/alignment and PT_INTERP's type spell namesz=0, descsz=32, type=3.
    start = phoff + 24
    struct.pack_into(endian+"II", base, start, 0, 32)
    note = base[start:start+44]
    assert old[5] >= len(note) and old[4] % 4 == 0
    base[old[4]:old[4]+len(note)] = note
    section = shoff + ordinal*stride
    struct.pack_into(endian+"II", base, section+4, 7, 0)
    struct.pack_into(endian+"II", base, section+32, 4, 0)
    files = []
    for label, pos in [("note-header", start), ("note-copy", old[4])]:
        struct.pack_into(endian+"II", base, section+16, pos, len(note))
        file = directory / label
        file.write_bytes(base)
        file.chmod(src.stat().st_mode & 0o777)
        files.append(file)
    return files


def note_bytes(file):
    data, _, _, _, _, _, rows = sections["table"](file)
    section = rows[".note.id"][1]
    return data[section[4]:section[4]+section[5]]


def rename(selected, reference, file, ref_expected, selected_expected):
    final_reads(reference, file, OLD)
    for tool, expected in [(reference, ref_expected), (selected, selected_expected)]:
        target = file.with_name(file.name + "-by-" + tool.name)
        reply = subprocess.run([tool, "--replace-needed", OLD, NEW, "--output", target, file],
                               env=ENV, capture_output=True)
        assert reply.returncode == expected, (file, tool, reply.stderr)
        if expected == 0:
            final_reads(reference, target, NEW)
        else:
            assert not target.exists()
            if expected == -signal.SIGABRT:
                assert b"lastReplaced + 1 < shdrs.size()" in reply.stderr
    print(file.name, file.stat().st_size, digest(file), ref_expected, selected_expected)


def declared_object(source, dest, offset, size):
    data, width, endian, _, _, _, rows = sections["table"](source)
    symbols, strings = (rows[name][1] for name in (".symtab", ".strtab"))
    assert (width, endian, symbols[9]) == (4, "<", 16)
    pool = data[strings[4]:strings[4] + strings[5]]
    for cell in range(symbols[4], symbols[4] + symbols[5], symbols[9]):
        name, _, _, info, _, _ = struct.unpack_from("<IIIBBH", data, cell)
        if info == 4 and pool[name:pool.index(0, name)] == b"no-rpath.c":
            out = bytearray(data)
            struct.pack_into("<IIBBH", out, cell + 4, 0x400000 + offset, size, 1, 0, 0xfff1)
            dest.write_bytes(out)
            return
    raise AssertionError("original local STT_FILE entry not found")


def singleton_cost(lean, directory, env):
    original = run("git", "-C", ROOT, "show", "6da947964:theory/ElfTheory/FirstPathPublication.lean").stdout.decode()
    pair = (HERE / "PairPlacement.lean").read_text()
    shared = pair[pair.index("/-- Reading a complete concatenation"):pair.index("/-- Use the selected EOF")]
    begin = original.index("  let pad :=", original.index("private theorem appended_parts"))
    end = original.index("private theorem decoded_retained", begin)
    replacement = """  let pad := ByteArray.mk (Array.replicate (p.pos-src.size) (0 : UInt8))
  have start : src.size+pad.size = p.pos := by
    have : pad.size = p.pos-src.size := Array.size_replicate
    omega
  obtain ⟨head,tail⟩ := PairProjection.split_stored out src.size (pad ++ p.payload) (p.tail.file.bytes src) installed
  obtain ⟨_,body⟩ := PairProjection.split_stored _ _ pad p.payload head
  exact ⟨by simpa [poolAt,start] using body,
    by simpa only [ByteArray.size_append,←Nat.add_assoc,start,Plan.tailArea,full] using tail⟩

"""
    helper = "import ElfTheory.FirstPath\nnamespace PairProjection\nopen Editor.Header\n" + shared + "end PairProjection\n"
    reduced = original[:begin] + replacement + original[end:]
    separate = "import SplitOnly\n" + reduced
    inline = reduced.replace("PairProjection.split_stored", "split_stored").replace(
        "private theorem appended_parts", shared + "private theorem appended_parts")
    for name, source in [("SplitOnly", helper), ("PublicationAblated", separate), ("PublicationInline", inline)]:
        (directory / (name + ".lean")).write_text(source)
        subprocess.run([lean, "-o", name + ".olean", name + ".lean"], cwd=directory, env=env, check=True)
    totals = [(len(s.splitlines()), len(s.encode())) for s in (original, separate + helper, inline)]
    assert totals == [(318, 20382), (323, 20521), (318, 20384)], totals
    print("FirstPathPublication (lines, bytes): original, shared module, inline", totals)


def paired_readings(lean, selected, broader, reference, directory):
    libs = [directory, *(ROOT / project / ".lake/build/lib/lean" for project in ("theory", "editor"))]
    env = {**ENV, "LEAN_PATH": ":".join(map(str, libs))}
    for name in ("PairPlacement", "PairReaders"):
        shutil.copy2(HERE / (name + ".lean"), directory)
        subprocess.run([lean, "-o", name + ".olean", name + ".lean"], cwd=directory, env=env, check=True)
    singleton_cost(lean, directory, env)
    def read(source, dest, mode, offset, size, expected=0):
        r = subprocess.run([lean, "--run", "PairReaders.lean", source, dest, mode, str(offset), str(size)],
                           cwd=directory, env=env, capture_output=True)
        assert r.returncode == expected, (source, mode, r.stderr)
        if expected:
            assert b"no jointly permitted offer" in r.stderr and not dest.exists()
    stock = FIXTURES / "no-rpath-mipsel"
    plain = directory / "stock-lean"
    read(stock, plain, "tight", 100, 0)
    assert plain.read_bytes() == (directory / "mipsel-after-pool").read_bytes()
    for name, offset, size in [("high", 101, 1), ("low", 100, 1), ("word", 100, 4)]:
        original = directory / name
        declared_object(stock, original, offset, size)
        first, reverse = (directory / (name + suffix) for suffix in ("-first", "-reverse"))
        run(selected, "--set-rpath", RUNPATH, "--output", first, original)
        assert original.read_bytes()[offset:offset+size] == first.read_bytes()[offset:offset+size]
        for before in (original, first):
            baseline = before.with_name(before.name + "-baseline-rename")
            run(reference, "--replace-needed", OLD, NEW, "--output", baseline, before)
            read(before, baseline, "baseline" if name == "high" else "baseline-lost", offset, size)
        run(broader, "--page-size", "4096", "--set-interpreter", INTERP, "--output", reverse, first)
        read(original, reverse, "existing", offset, size)
        rename(selected, reference, reverse, 0, 1)
        next_read = "renamed" if name == "high" else "renamed-lost"
        read(original, reverse.with_name(reverse.name + "-by-" + reference.name), next_read, offset, size)
        tight = directory / (name + "-tight")
        read(original, tight, "tight", offset, size, 0 if name == "high" else 1)
        if name != "high":
            padded = directory / (name + "-padded")
            read(original, padded, "low", offset, size, 0 if name == "low" else 1)
        if name == "word":
            continue
        chosen = tight if name == "high" else padded
        assert chosen.stat().st_size == (8975 if name == "high" else 9217)
        rename(selected, reference, chosen, 0, 1)
        read(original, chosen.with_name(chosen.name + "-by-" + reference.name), next_read, offset, size)


def compare(selected, broader, reference, directory, save):
    files = sorted(FIXTURES.glob("no-rpath-*"))
    widths = []
    admitted = {"print": [], "first": [], "after-interpreter": [], "combined": []}
    for file in files:
        data, _, _, _, _, _, rows = sections["table"](file)
        interp = rows[".interp"][1]
        assert interp[1] == 1 and interp[2] & 2 and interp[4] + interp[5] <= len(data)
        assert rows[".dynstr"][0] != rows[".interp"][0]
        widths.append(interp[5])
        arch = file.name.removeprefix("no-rpath-")
        part, out = directory / "interpreter-only", directory / "inventory"
        set_interp = [broader, "--page-size", "4096", "--set-interpreter", INTERP]
        set_first = [selected, "--set-rpath", RUNPATH, "--output", out]
        run(*set_interp, "--output", part, file)
        for family, cmd in [
            ("print", [selected, "--page-size", "4096", "--print-rpath", file]),
            ("first", [*set_first, file]),
            ("after-interpreter", [*set_first, part]),
            ("combined", [*set_interp, "--set-rpath", RUNPATH, "--output", out, file]),
        ]:
            if subprocess.run(cmd, env=ENV, capture_output=True).returncode == 0:
                admitted[family].append(arch)
    assert len(widths) == 16 and len(INTERP) + 1 not in widths
    assert admitted["print"] == [] and len(admitted["combined"]) == 16
    assert admitted["first"] == ["amd64", "kfreebsd-amd64", "mips", "mipsel"]
    assert admitted["after-interpreter"] == ["amd64", "kfreebsd-amd64"]
    print("Original counted section extents", sorted(set(widths)), "requested", len(INTERP) + 1)
    print("Admitted official files", admitted)
    assert run(broader, "--page-size", "4096", "--print-interpreter", broader).stdout == INTERP + b"\n"
    for arch in ["amd64", "mips", "mipsel"]:
        original = FIXTURES / ("no-rpath-" + arch)
        part = directory / (arch + "-interp")
        first = directory / (arch + "-first")
        combined = directory / (arch + "-combined")
        forward, reverse = [directory / (arch + order) for order in ("-forward", "-reverse")]
        set_interp = [broader, "--page-size", "4096", "--set-interpreter", INTERP]
        set_path = [selected, "--set-rpath", RUNPATH]
        run(*set_interp, "--set-rpath", RUNPATH, "--output", combined, original)
        run(*set_interp, "--output", part, original)
        forward.write_bytes(b"destination sentinel")
        result = subprocess.run([*set_path, "--output", forward, part], env=ENV, capture_output=True)
        run(*set_path, "--output", first, original)
        run(*set_interp, "--output", reverse, first)
        selected_rename = 0 if arch == "amd64" else 1
        rename(selected, reference, combined, -signal.SIGABRT, selected_rename)
        rename(selected, reference, reverse, 0, selected_rename)
        if arch == "amd64":
            assert result.returncode == 0 and forward.read_bytes() == reverse.read_bytes()
            rename(selected, reference, forward, 0, selected_rename)
        else:
            assert result.returncode == 1 and forward.read_bytes() == b"destination sentinel"
        if arch == "mipsel":
            out = directory / "mipsel-after-pool"
            assert digest(first) == "7861237439b792b0f4ce5ca56f45c9bfd978975b9872231b67c31b9a3c1cce88"
            after_pool(first, out)
            assert digest(out) == "05faa9f28a621da35cffa4a96b371e29f3d766b359e13ab87dd51e839bfd7fcb"
            borrowed_terminator(reference, out, directory)
            rename(selected, reference, out, 0, selected_rename)
            if save:
                shutil.copy2(out, save)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("selected", type=Path)
    cli.add_argument("broader", type=Path)
    cli.add_argument("--output", type=Path, help="save the 8,975-byte MIPSel result here")
    cli.add_argument("--lean", type=Path, help="check the joint Lean constructor and the original size-word subscribers")
    args = cli.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-interpreter-after-pool-") as tmp:
        print("Selected and broader", digest(args.selected), digest(args.broader))
        directory = Path(tmp)
        selected, broader, reference = args.selected.resolve(), args.broader.resolve(), upstream(directory)
        compare(selected, broader, reference, directory, args.output)
        if args.lean:
            paired_readings(args.lean.resolve(), selected, broader, reference, directory)
