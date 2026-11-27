"""Compare the actual fitting-interpreter command with the selected relocation readers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import os
import runpy
import shutil
import struct
import tarfile
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def run(*args, cwd=None, rc=0, **kw):
    r = subprocess.run(args, cwd=cwd, capture_output=True, **kw)
    assert r.returncode == rc, (args, r.returncode, r.stdout, r.stderr)
    return r.stdout


def original_part(text, first, following):
    return text[text.index(first):text.index(following)]


def build(work):
    builder = runpy.run_path(str(HERE / "ordinary-command.py"))
    bats = Path.home() / "Packages/mathlib4/.lake/packages/batteries"
    broad, small = work / "broad", work / "small"
    # The selected relocation reader is evolving. Compile the exact before-state.
    source = work / "source"
    source.mkdir()
    with subprocess.Popen(["git", "archive", "96d65a49f", "theory", "editor/Editor",
                           "editor/lakefile.lean", "editor/lake-manifest.json", "editor/lean-toolchain",
                           "tests/no-rpath-prebuild", str((HERE / "Source.lean").relative_to(ROOT))],
                          cwd=ROOT, stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as snapshot:
            snapshot.extractall(source, filter="data")
        assert proc.wait() == 0
    builder["build"](broad, "format", bats, source)
    small.mkdir()
    for f in ("ReplacementCmd.lean", "lean-toolchain", "lakefile.toml"):
        shutil.copy(broad / f, small / f)
    full = (broad / "OwnedInterpreter.lean").read_text()
    core = full[:full.index("def coherent")].replace("import Editor.Dynamic", "import Editor.SectionSymbols")
    core += original_part(full, "def sectionFields", "def available")
    core += original_part(full, "/-- Each reader reopens", "private instance")
    core += original_part(full, "/-- PT_PHDR", "/-- The earliest overlapping")
    (small / "OwnedInterpreter.lean").write_text(core + "end Editor.Interpreter\n")
    src = (broad / "Retained.lean").read_text().replace("import OwnedInterpreter", "import OwnedInterpreter\nimport ElfTheory.FirstPathO32")
    src = src.replace(original_part(src, "  let support ← Dynamic.memorySupport", "  let metadata :="), "")
    src = src.replace("  guard (!t.1.overlaps", """  let o ← ElfTheory.Removal.original? src true
  let targets := [Area.mk q.file.pos raw.size, Area.mk size.1 size.2.size]
  let spans ← if o.root.machine == 8 then ElfTheory.FirstPathO32.protect? src o.root o.rows t.2 targets
    else ElfTheory.Removal.subscribers? src o.root o.rows targets
  let spans := held ++ spans
  guard (!t.1.overlaps""")
    (small / "Retained.lean").write_text(src)
    run("lake", "build", "interp-comparison", cwd=small)
    proof = (source / (HERE / "Source.lean").relative_to(ROOT)).read_text().replace("open private kernelPath from Editor.Interpreter",
                                                    "open private kernelPath from OwnedInterpreter")
    (small / "Checked.lean").write_text("import Batteries.Tactic.OpenPrivate\n" + proof)
    libs = [small, small / ".lake/build/lib/lean", source / "theory/.lake/build/lib/lean",
            source / "editor/.lake/build/lib/lean", bats / ".lake/build/lib/lean"]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libs))}
    run("lean", "-DwarningAsError=true", "-o", "Checked.olean", "Checked.lean", cwd=small, env=env)
    (small / "Certificate.lean").write_text("""import Checked
def main (args : List String) : IO Unit := do
  let path :: files := args | throw (IO.userError "missing path")
  for file in files do
    unless (Retained.Four.certificate? (← IO.FS.readBinFile file) path.toUTF8).isSome do
      throw (IO.userError file)
""")
    tools = [d / ".lake/build/bin/interp-comparison" for d in (broad, small)]
    print("broad and selected", [hashlib.sha256(t.read_bytes()).hexdigest() for t in tools])
    return tools, env


def link_native(work):
    (work / "main.c").write_text('#include <stdio.h>\nextern volatile unsigned char witness __attribute__((weak));\nint main(void) { printf("%u\\n", witness); return 0; }\n')
    (work / "value.S").write_text('.section .rodata,"a"\n.globl provider_byte\nprovider_byte:\n.byte 81\n.section .note.GNU-stack,"",@progbits\n')
    run("cc", "-fPIC", "-pie", "-Wl,-E,--no-relax,--dynamic-linker=./loader-original",
        "main.c", "value.S", "-o", "base", cwd=work)
    for name in ("loader-original", "ld"):
        (work / name).symlink_to("/lib/ld-linux-aarch64.so.1")
    data = bytearray((work / "base").read_bytes())
    shoff, = struct.unpack_from("<Q", data, 40)
    stride, count, names = struct.unpack_from("<HHH", data, 58)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + stride*i) for i in range(count)]

    def spelling(table, offset):
        start = table[4] + offset
        return bytes(data[start:data.index(0, start)])

    sections = {spelling(rows[names], row[0]): i for i, row in enumerate(rows)}
    interp = rows[sections[b".interp"]]
    sym = rows[sections[b".dynsym"]]
    rel = rows[sections[b".rela.dyn"]]
    symbols = {}
    for i in range(sym[5] // sym[9]):
        at = sym[4] + i * sym[9]
        label, info, _, _, _, size = struct.unpack_from("<IBBHQQ", data, at)
        symbols[spelling(rows[sym[6]], label)] = (i, at, info, size)
    target, at, info, size = symbols[b"provider_byte"]
    assert info % 16 == 0 and size == 0
    old = symbols[b"witness"][0]
    [operand] = [p + 8 for p in range(rel[4], rel[4] + rel[5], rel[9])
                 if struct.unpack_from("<Qq", data, p+8) == (old*2**32 + 1025, 0)]
    struct.pack_into("<Q", data, operand, target*2**32 + 1025)
    for i in (2, 3):
        struct.pack_into("<HQ", data, at + 6, sections[b".interp"], interp[3] + i)
        out = work / f"watch{i}"
        out.write_bytes(data)
        out.chmod(0o755)


def official(work, tools):
    small_domain = {"amd64", "kfreebsd-amd64", "mips", "mipsel"}
    for original in sorted((work/"source/tests/no-rpath-prebuild").glob("no-rpath-*")):
        admitted = original.name.removeprefix("no-rpath-") in small_domain
        for tool in tools:
            rc = int(tool == tools[1] and not admitted)
            out = work / "official"
            out.write_bytes(b"previous")
            run(tool, "--set-interpreter", "/x", "--output", out, original, rc=rc)
            if rc:
                assert out.read_bytes() == b"previous"
            else:
                assert run(tool, "--print-interpreter", out) == b"/x\n"


def native(work, tools, env):
    link_native(work)
    files = [work / "watch2", work / "watch3"]
    run("lean", "--run", "Certificate.lean", "./ld", *files, cwd=work / "small", env=env)
    print(run("lake", "env", "lean", "--run", HERE / "OriginalOwners.lean", "./ld", *files, cwd=work / "broad").decode())
    for i, src in enumerate(files):
        for bind in ({}, {"LD_BIND_NOW": "1"}):
            assert run(src, cwd=work, env={**os.environ, **bind}) == [b"108\n", b"111\n"][i]
        for tool in tools:
            reject = i == 1 and tool == tools[0]
            dst = work / "result"
            dst.write_bytes(b"previous")
            dst.chmod(0o755)
            assert run(tool, "--print-interpreter", "--set-interpreter", "./ld", "--output", dst, src, rc=int(reject)) == b"./loader-original\n"
            if reject:
                assert dst.read_bytes() == b"previous"
            else:
                assert run(tool, "--print-interpreter", dst) == b"./ld\n"
                for bind in ({}, {"LD_BIND_NOW": "1"}):
                    assert run(dst, cwd=work, env={**os.environ, **bind}) == [b"108\n", b"100\n"][i]


def o32(work, tools, args):
    for arch, order in [("mips", ">"), ("mipsel", "<")]:
        image = bytearray((work/"source/tests/no-rpath-prebuild" / f"no-rpath-{arch}").read_bytes())
        word = struct.Struct(order + "I")
        get = lambda p: word.unpack_from(image, p)[0]
        half = lambda p: struct.unpack_from(order + "H", image, p)[0]
        [ph] = [p for p in range(get(28), get(28)+half(42)*half(44), half(42)) if get(p) == 3]
        base = get(ph+8)
        [sh] = [p for p in range(get(32), get(32)+half(46)*half(48), half(46))
                if get(p+4) == 1 and get(p+16) == get(ph+4)]
        # O32 main follows its original primary GOT word, returning the pointed-to byte.
        for i, op in enumerate([0x3c080041, 0x8d09084c, 0, 0x91220000, 0, 0x03e00008, 0]):
            word.pack_into(image, 0x510+4*i, op)
        guest = work / ("guest-" + arch)
        (guest / "lib").mkdir(parents=True)
        for name in ("libc.so.6", "ld.so.1"):
            shutil.copy(getattr(args, arch) / name, guest / "lib" / name)
        shutil.copy(guest / "lib/ld.so.1", guest / "x")
        def live(file, rc):
            for bind in ([], ["-E", "LD_BIND_NOW=1"]):
                run(args.qemu / ("qemu-" + arch), "-L", guest, *bind, file, rc=rc)
        sources = []
        for tag, pointer, before, after in [("first", base, 47, 47), ("second", base+1, 108, 120),
                                            ("constant", 0x4007ec, 72, 72)]:
            word.pack_into(image, 0x84c, pointer)
            f = work / (arch + tag)
            sources.append(f)
            f.write_bytes(image)
            f.chmod(0o755)
            live(f, before)
            out = work / "result"
            for t in tools:
                reject = tag != "constant"
                out.write_bytes(b"previous")
                run(t, "--set-interpreter", "/x", "--output", out, f, rc=int(reject))
                if reject:
                    assert out.read_bytes() == b"previous"
                else:
                    live(out, after)
            plain = bytearray(image)
            pos = get(ph+4)
            plain[pos:pos+3] = b"/x\0"
            word.pack_into(plain, sh+20, 3)
            out.write_bytes(plain)
            live(out, after)
        print(run("lake", "env", "lean", "--run", HERE / "OriginalOwners.lean", "/x", *sources, cwd=work/"broad").decode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("qemu", "mips", "mipsel"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-interp-ownership-") as tmp:
        work = Path(tmp)
        tools, proof = build(work)
        official(work, tools)
        native(work, tools, proof)
        o32(work, tools, args)
