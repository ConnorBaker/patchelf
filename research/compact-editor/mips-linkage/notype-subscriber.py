"""Read one exported byte from the original and from every accepted ordinary DEBUG output."""
import argparse
import platform
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ELF = runpy.run_path(str(HERE / "named-stop.py"))


def definition(raw, kind, offset, size, binding):
    data = bytearray(raw)
    rows, dynamic, _ = ELF["stop"](data)
    ELF["enroll"](data, rows, dynamic, rows[dynamic][3] + offset)
    for section in (2, 11):
        table, = [row for row in rows if row[1] == section]
        names = rows[table[6]][4]
        for pos in range(table[4], table[4] + table[5], table[9]):
            start = names + struct.unpack_from("<I", data, pos)[0]
            if data[start:data.index(0, start)] == b"buf":
                data[pos + 4] = 16*binding + kind
                struct.pack_into("<Q", data, pos + 16, size)
                break
        else:
            raise AssertionError("no buf symbol")
    return data


def run(work, tools):
    original, src, out = [work / name for name in ["official.so", "in", "out"]]
    subprocess.run(["cc", "-fPIC", "-O2", "-g", "-Wl,--disable-new-dtags", "-shared", "-L.",
                    "-Wl,-z,noexecstack", "tests/simple.c", "-o", original], cwd=ROOT, check=True)
    raw = original.read_bytes()
    _, _, stop = ELF["stop"](raw)
    for label, kind, offset, size, binding in [
        ("object", 1, 0, 1, 1), ("global", 0, 0, 1, 1), ("weak", 0, 0, 1, 2),
        ("adjacent", 0, 1, 1, 1), ("unsized", 0, 0, 0, 1),
    ]:
        src.write_bytes(definition(raw, kind, offset, size, binding))
        ELF["guest"](src, 0 if offset else 1)
        for role, tool in tools:
            out.write_bytes(b"sentinel")
            result = subprocess.run([tool, "--add-debug-tag", "--output", out, src], capture_output=True)
            refused = label == "object" or (role == "qualified" and label in ["global", "weak"])
            if refused:
                assert result.returncode == 1 and out.read_bytes() == b"sentinel", (label, result.stderr)
                print(role, label, "refused")
            else:
                assert result.returncode == 0, (label, result.stderr)
                ELF["guest"](out, 0 if offset else 21)
                print(role, label, "guest", 0 if offset else 21)

    # The named ADD publishes a new NEEDED at the former stop without DEBUG.
    rows, dyn, _ = ELF["stop"](raw)
    for shift in (0, 1):
        offset = stop - rows[dyn][4] + shift
        src.write_bytes(definition(raw, 0, offset, 1, 1))
        ELF["guest"](src, 0)
        for role, tool in tools:
            if role == "broad":
                continue
            out.write_bytes(b"sentinel")
            cmd = subprocess.run([tool, "--add-needed", "libc.so.6", "--output", out, src], capture_output=True)
            if role == "qualified" and shift == 0:
                assert cmd.returncode and out.read_bytes() == b"sentinel", cmd.stderr
                print(role, "named ADD changed-byte refused")
            else:
                assert cmd.returncode == 0, cmd.stderr
                ELF["guest"](out, int(shift == 0))
                print(role, "named ADD first stop byte +", shift, "guest", int(shift == 0))

    # The optional fixed-point check is independent of the stronger byte subscriber.
    if any(role == "broad" for role, _ in tools):
        data = bytearray(raw)
        rows, _, _ = ELF["stop"](data)
        names = rows[struct.unpack_from("<H", data, 62)[0]]
        start = data.index(b".dynstr\0", names[4], names[4] + names[5])
        data[start + 1] = ord("q")
        ELF["ROW"].pack_into(data, stop, 21, 73)
        src.write_bytes(data)
        ELF["guest"](src, 0)
        for role, tool in tools:
            out.write_bytes(b"sentinel")
            result = subprocess.run([tool, "--add-debug-tag", "--output", out, src], capture_output=True)
            if role == "broad":
                assert result.returncode == 0 and out.read_bytes() == data
            print(role, "active with renamed .dynstr", result.returncode,
                  "identical" if out.read_bytes() == data else "sentinel" if out.read_bytes() == b"sentinel" else "changed")


def phases(work, tools):
    loader = Path("/lib/ld-linux-aarch64.so.1")
    if platform.machine() != "aarch64" or not loader.is_file():
        print("dual-role AArch64/glibc control skipped")
        return
    asm, dso = work / "entry.S", work / "dual.so"
    asm.write_text(""".text
.globl _start
.type _start,%function
_start:
    adrp x1, _DYNAMIC
    add x1, x1, :lo12:_DYNAMIC
    ldr x0, [x1, #8]
    cmp x0, #0
    cset w0, ne
    mov w8, #93
    svc #0
.section .note.GNU-stack,"",%progbits
""")
    subprocess.run(["cc", "-shared", "-fPIC", "-O2", "-g", "tests/simple.c", asm, "-Wl,-e,_start",
                    "-Wl,-z,noexecstack", "-o", dso], cwd=ROOT, check=True)
    raw = bytearray(dso.read_bytes())
    rows, dyn, stop = ELF["stop"](raw)
    start = rows[dyn][4]
    assert stop + 32 <= start + rows[dyn][5]
    raw[start+16:stop+32] = raw[start:stop+16]
    ELF["ROW"].pack_into(raw, start, 30, 0)  # DT_FLAGS with no flags.
    for offset, width in [(8, 8), (7, 1)]:
        src, out = work / "in", work / "out"
        src.write_bytes(definition(raw, 0, offset, width, 1))
        def observe(path, status):
            code = """import ctypes, sys
lib = ctypes.CDLL(sys.argv[1])
word = ctypes.c_uint64 if sys.argv[2] == "8" else ctypes.c_ubyte
assert word.in_dll(lib, "buf").value == 0 and lib.main(0, None) == 0
"""
            assert subprocess.check_output([sys.executable, "-c", code, path, str(width)]) == b"Hello World\n"
            assert subprocess.run([loader, path]).returncode == status
        observe(src, 0)
        for role, tool in tools:
            out.write_bytes(b"sentinel")
            r = subprocess.run([tool, "--add-debug-tag", "--output", out, src], capture_output=True)
            if role == "qualified" and offset == 8:
                assert r.returncode and out.read_bytes() == b"sentinel", r.stderr
                print(role, "first operand refused")
            else:
                assert r.returncode == 0, r.stderr
                observe(out, 1)
                print(role, "declared offset", offset, "dlopen buf 0, executable first operand nonzero")


def prove(source):
    """Compare the original and parameterized acquisition functions, including their traces."""
    path = "theory/ElfTheory/PoolUses.lean"
    old = subprocess.check_output(["git", "show", "fe869f877:" + path], cwd=ROOT, text=True)
    before = old[old.index("private def objectAt"):old.index("private def symbolNames")]
    before = before.replace("abbrev Object := Area × List (Area × ByteArray)", "")
    select = old[old.index("def objectsFor"):old.index("/-- Compose a visible")]
    changed = source.read_text()
    kernel = changed[:changed.rindex("end ElfTheory.PoolUses")] + "\nnamespace Prior\n" + before + select + """
end Prior
example : @objectsWith false = @Prior.objectsFor := rfl
end ElfTheory.PoolUses
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "theory", input=kernel, text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qualified", type=Path)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--broad", type=Path)
    parser.add_argument("--prove", type=Path, help="also kernel-check original object-only projection on a patched PoolUses.lean")
    args = parser.parse_args()
    if args.prove:
        prove(args.prove)
    executables = [(key, p.resolve()) for key, p in vars(args).items() if p and key != "prove"]
    with TemporaryDirectory(prefix="elf-symbol-byte-") as temp:
        run(Path(temp), executables)
        phases(Path(temp), executables)
