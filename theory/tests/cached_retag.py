"""Retag a cached ELF search path and reread the descriptor, live provider and an opaque NOTE."""
import argparse
from pathlib import Path
import re
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from replacement_command import COMMAND
from table_extent import ENV, READERS, run
from needed_wire import THEORY

ROOT = THEORY.parent
PACKAGE = ROOT / "research/compact-editor/strict-shorter/program-extent/path-operand.py"


def observer(work):
    notes = runpy.run_path(str(ROOT / "editor/tests/resolution_note.py"))["NOTES"]
    main = r"""
static int payload(struct dl_phdr_info *o, size_t n, void *arg) {
    if (strcmp(o->dlpi_name, arg)) return 0;
    for (unsigned i = 0; i < o->dlpi_phnum; ++i) {
        const ElfW(Phdr) *p = &o->dlpi_phdr[i];
        if (p->p_type == PT_NOTE && p->p_memsz == 1)
            printf("byte %u\n", *(const unsigned char *)(o->dlpi_addr + p->p_vaddr));
    }
    return 1;
}
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    int (*call)(void) = h ? dlsym(h, "call") : NULL;
    if (!call || !dl_iterate_phdr(notes, argv[1])) return 1;
    dl_iterate_phdr(payload, argv[1]);
    printf("provider %d\n", call());
}
"""
    probe = work / "reader"
    run("cc", "-x", "c", "-", "-ldl", "-o", probe, input=(notes + main).encode())
    return probe


def label_rebinding(work, source, word, reference, candidate, readings):
    """An unused prefix of the section-name table spans the changed DYNAMIC tag."""
    data = bytearray(source.read_bytes())
    _, sections = READERS["rows"](data)
    index, = struct.unpack_from("<H", data, 62)
    header, labels = sections[index]
    start, length = labels[4:6]
    gap = start - (word - 1)
    assert gap > 0 and data[word-1:word+1] == bytes((0, 15)) and data[start+length-1] == 0
    struct.pack_into("<QQ", data, header+24, word-1, length+gap)
    for row, values in sections[1:]:
        struct.pack_into("<I", data, row, values[0]+gap)
    original, manual, oracle, out = (work / ("label-" + n + ".so") for n in ("old","manual","cpp","lean"))
    original.write_bytes(data)
    data[word] = 29
    manual.write_bytes(data)
    run(reference, "--set-rpath", "A", "--output", oracle, original, cwd=work)
    assert oracle.read_bytes() == manual.read_bytes()
    def names(file):
        result = run("readelf", "-SW", file)
        assert not result.stderr
        return re.findall(rb"^\s*\[\s*\d+\]\s+(\.\S+)", result.stdout, re.MULTILINE)
    old_names = names(source)
    assert b".note.nixos.ldcache" in old_names and all(names(f) == old_names for f in (original, manual, oracle))
    # A consumer subscribing to the *whole* section can distinguish the retag at offset 1.
    assert run("readelf", "-x", ".shstrtab", original).stdout != run("readelf", "-x", ".shstrtab", manual).stdout
    packets, lines = readings(original)
    assert (packets, lines) == readings(source) and lines[-1] == b"provider 31"
    assert readings(manual) == (packets, [*lines[:-1], b"provider 79"])
    out.write_bytes(b"previous destination")
    refused = subprocess.run([candidate, "--set-rpath", "A", "--output", out, original], cwd=work, env=ENV, capture_output=True)
    assert refused.returncode == 1 and out.read_bytes() == b"previous destination"
    return original, manual


def check(work, reference, candidate, proof):
    runpy.run_path(str(PACKAGE))["package"](work)
    plain, marked, source, out = [work / n for n in ("package.so", "cached.so", "source.so", "edited.so")]
    probe = observer(work)
    env = ENV | {"LD_LIBRARY_PATH": "B"}

    def readings(file, search_env=env):
        live = subprocess.run([probe, file], cwd=work, env=search_env, check=True, capture_output=True).stdout.splitlines()
        data = file.read_bytes()
        _, sections = READERS["rows"](data)
        label_index = struct.unpack_from("<H", data, 62)[0]
        pool = sections[label_index][1][4]
        packets = [data[row[4]:row[4]+row[5]] for _, row in sections
                   if row[1] == 7 and READERS["spelling"](data, pool+row[0]) == b".note.nixos.ldcache"]
        return packets, live

    run(reference, "--build-resolution-cache", "--output", marked, plain, cwd=work)
    raw = marked.read_bytes()
    programs, sections = READERS["rows"](raw)
    fields, *_ = READERS["roots"](raw, programs, sections)
    (word,) = [pos-8 for tag, _, pos in fields if tag == 29]
    (dyn,) = [p for _, p in programs if p[0] == 2]
    ((header, eh),) = [(pos, p) for pos, p in programs if p[0] == 0x6474e550]
    packets, original = readings(marked)
    assert len(packets) == 1 and original[-1] == b"provider 79"
    (desc,) = original[:-1]
    assert desc == b"cache " + packets[0][20:20+struct.unpack_from("<I", packets[0], 4)[0]].hex().encode()

    for tag, force in [(15, []), (29, ["--force-rpath"])]:
        target = 29 if tag == 15 else 15
        for offset in (None, 0, 1):
            data = bytearray(raw)
            struct.pack_into("<Q", data, word, tag)
            if offset is not None:
                va = dyn[3] + word - dyn[2] + offset
                struct.pack_into("<IIQQQQQQ", data, header, 4, 4, eh[2], va, va, 1, 1, 4)
            source.write_bytes(data)
            held = [] if offset is None else [f"byte {tag if offset == 0 else 0}".encode()]
            assert readings(source) == (packets, [desc, *held, b"provider 31" if tag == 15 else b"provider 79"])
            if tag == 15 and offset is None:
                old, feasible = label_rebinding(work, source, word, reference, candidate, readings)
                if proof:
                    run("lake", "env", "lean", "-DwarningAsError=true", "--run", THEORY/"tests/AdditionSource.lean",
                        "--label-trace", old, feasible, cwd=proof)
            if proof:
                result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    THEORY/"tests/AdditionSource.lean", *force, "--set-rpath", "A", source], cwd=proof, env=ENV)
                assert result.returncode == int(offset == 0)
            for op in (["--set-rpath", "A"], ["--shrink-rpath"]):
                oracle = work / "oracle.so"
                run(reference, *force, *op, "--output", oracle, source, cwd=work)
                live = [] if offset is None else [f"byte {target if offset == 0 else 0}".encode()]
                assert readings(oracle) == (packets, [desc, *live, b"provider 79" if target == 29 else b"provider 31"])
                for prints in ([], ["--print-rpath"]):
                    out.write_bytes(b"previous destination")
                    result = subprocess.run([candidate, *prints, *force, *op, "--output", out, source], cwd=work, env=ENV, capture_output=True)
                    assert result.returncode == int(offset == 0) and result.stdout == (b"A\n" if prints else b""), result
                    assert out.read_bytes() == (b"previous destination" if offset == 0 else oracle.read_bytes())
                if offset != 0:
                    assert readings(out) == readings(oracle)
                    for tool in (reference, candidate):
                        rebuilt = work / "rebuilt.so"
                        run(tool, "--build-resolution-cache", "--output", rebuilt, out, cwd=work)
                        assert rebuilt.read_bytes() == out.read_bytes()

    for tag in (24, 29):
        data = bytearray(raw)
        struct.pack_into("<QQ", data, word, tag, 0)  # DT_BIND_NOW leaves the file pathless.
        source.write_bytes(data)
        for tool in (reference, candidate):
            for op in (["--set-rpath", ""], ["--shrink-rpath"]):
                run(tool, *op, "--output", out, source, cwd=work)
                expected = ([], [b"provider 79"]) if tag == 24 else (packets, original)
                assert readings(out) == expected
                if tag == 29:
                    fail = subprocess.run([tool, "--build-resolution-cache", "--output", work/"again.so", out], cwd=work, env=ENV, capture_output=True)
                    assert fail.returncode == 1

    # Pool extension changes bytes of a section directory the successful NOTE interpretation fetched.
    (work / "Q").mkdir()
    (work / "Q/libchoice.so").symlink_to(work / "B/libchoice.so")
    run(candidate, "--set-rpath", "Q", "--output", out, plain, cwd=work)
    shoff = struct.unpack_from("<Q", plain.read_bytes(), 40)[0]
    stride, count = struct.unpack_from("<HH", plain.read_bytes(), 58)
    assert out.read_bytes()[shoff:shoff+stride*count] != plain.read_bytes()[shoff:shoff+stride*count]
    assert readings(plain, ENV) == ([], [b"provider 31"]) and readings(out, ENV) == ([], [b"provider 79"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, default=COMMAND)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--proof", type=Path, help="built theory checkout for the original-only source witness")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-cached-retag-") as name:
        work = Path(name)
        check(work, args.reference.resolve() if args.reference else upstream(work), args.candidate.resolve(), args.proof)
