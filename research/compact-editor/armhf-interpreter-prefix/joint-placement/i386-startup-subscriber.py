"""Distinguish i386 loader setup, code reached by the lazy path, and an explicit application read."""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import signal
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE / "i386-startup.py"))
run = fixture["run"]
PATH = "$ORIGIN/providers"
SECTION_TRIALS = {
    "bc4dccbdde92f1cb598baaeb88aa0da6d336a4d98c14fd41bc235f0b4b549e98",
    "ca87282041312cd8936f0b67582e17322e76cb80935a245a6b0332156e34fe63",
}


def relative_alias(tool, work, qemu, guest, providers, raw, expected):
    def install(name, contents):
        dest = work / name
        dest.write_bytes(contents)
        dest.chmod(0o755)
        return dest

    def compare(src, bias, statuses, from_path=False):
        entry = struct.unpack_from("<I", src.read_bytes(), 24)[0]
        search = [] if from_path else ["-E", f"LD_LIBRARY_PATH={providers}"]
        for flags, status in zip([[], ["-E", "LD_BIND_NOW=1"]], statuses, strict=True):
            out, _ = run(qemu, "-L", guest, *search, *flags, "-E", "LD_SHOW_AUXV=1", src, status=status)
            actual, = (int(l.split()[1], 16) for l in out.splitlines() if l.startswith(b"AT_ENTRY:"))
            assert actual == entry + bias
            if status == 0:
                assert out.endswith(b"Hello world\n")
        print(src.name, f"e_entry={entry:#x} AT_ENTRY={entry+bias:#x}", "lazy/eager", statuses)

    # On the upstream ET_EXEC, replace the old GLOB_DAT with RELATIVE to puts' lazy slot.
    old = struct.pack("<II", 0x8049634, 0x206)
    alias = struct.pack("<II", 0x8049644, 8)
    assert raw[0x298:0x2a0] == old and raw[0x2a0:0x2a8] == struct.pack("<II", 0x8049644, 0x107)
    source = install("fixed-alias", raw[:0x298] + alias + raw[0x2a0:])
    compare(source, 0, [0, 0])
    run(tool, "--set-rpath", PATH, "--output", work / "stock-edited", fixture["FIXTURES"] / "no-rpath-i386")
    ordinary = (work / "stock-edited").read_bytes()
    assert ordinary[0x298:0x2a0] == old
    feasible = install("fixed-feasible", ordinary[:0x298] + alias + ordinary[0x2a0:])
    assert run(tool, "--print-rpath", "--print-needed", feasible)[0] == b"$ORIGIN/providers\nlibc.so.6\n"
    compare(feasible, 0, [0, 0], from_path=True)
    public = work / "fixed-public"
    run(tool, "--set-rpath", PATH, "--output", public, source, status=int(expected == "refuse"))
    if expected == "publish":
        published = public.read_bytes()
        assert published == feasible.read_bytes()
        print("public matches the independently derived file", sha256(published).hexdigest())
        compare(public, 0, [0, 0], from_path=True)
    else:
        assert not public.exists()
        print("fixed alias refused; independent file runs")

    # A PIC PIE calls exactly one private provider. Its RELATIVE initially applies to .data.
    sdk = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    for name, asm in [("main", """.text
.globl _start
.hidden _start
_start: call 1f
1: popl %ebx
   addl $_GLOBAL_OFFSET_TABLE_+(.-1b), %ebx
   call example@PLT
   movl %eax, %ebx
   movl $1, %eax
   int $0x80
.data
.long _start
"""), ("provider", ".globl example\n.type example,@function\nexample: movl $42, %eax\nret\n")]:
        source = work / (name+".s")
        source.write_text(asm)
        run(sdk/"clang", "-target", "i386-linux-gnu", "-c", source, "-o", work/(name+".o"))
    library = providers / "libexample.so"
    run(sdk/"ld.lld", "-m", "elf_i386", "-shared", "-soname", library.name, "-o", library, work/"provider.o")
    pie = work / "pie"
    run(sdk/"ld.lld", "-m", "elf_i386", "-pie", "--dynamic-linker", "/lib/ld-linux.so.2",
        "-o", pie, work/"main.o", library)
    compare(pie, 0x400000, [42, 42])
    data = bytearray(pie.read_bytes())
    elf = fixture["Elf"](data)
    _, rel = elf.section(b".rel.dyn")
    _, plt = elf.section(b".rel.plt")
    assert rel[5] == 8 and plt[5] == 8
    original, kind = struct.unpack_from("<II", data, rel[4])
    target, info = struct.unpack_from("<II", data, plt[4])
    assert kind == 8 and info & 255 == 7 and target != original
    struct.pack_into("<I", data, rel[4], target)
    compare(install("pie-alias", data), 0x400000, [-signal.SIGSEGV, 42])


def check(tool, work, fixed_alias):
    qemu, guest, _, library = fixture["guest_kit"](work)
    providers = work / "providers"
    providers.mkdir()
    (providers / "libc.so.6").symlink_to(library)
    stock = fixture["FIXTURES"] / "no-rpath-i386"
    raw = stock.read_bytes()
    relative_alias(tool, work, qemu, guest, providers, raw, fixed_alias)
    original, edited = work / "original", work / "edited"

    def observe(file, lazy_status=0):
        # Only the unedited input still uses an external search path.
        search = ["-E", f"LD_LIBRARY_PATH={providers}"] if file == original else []
        for bind, status in [([], lazy_status), (["-E", "LD_BIND_NOW=1"], 0)]:
            output, _ = run(qemu, "-L", guest, *search, *bind, file, status=status)
            if status == 0:
                assert output == b"Hello world\n"

    for delta in (0, 1):
        data = bytearray(raw)
        # PLT push 0; JMP rel32 now reaches 16 bytes of executable file-backed data.
        # CMP BYTE PTR [DT_STRSZ+delta], original; JNE fail; JMP PLT0; fail: UD2.
        at, plt0, field = 0x178, 0x2e0, 0x80495a0
        assert data[0x2f6:0x300] == bytes.fromhex("68 00 00 00 00 e9 e0 ff ff ff")
        assert data[0x174:at] == b"GNU\0" and data[0x5a0:0x5a4] == struct.pack("<I", 74)
        data[at:at+16] = (b"\x80\x3d" + struct.pack("<I", field+delta) + bytes([74 if delta == 0 else 0]) +
                          b"\x75\x05\xe9" + struct.pack("<i", plt0-(at+14)) + b"\x0f\x0b")
        struct.pack_into("<i", data, 0x2fc, at-0x300)
        original.write_bytes(data)
        original.chmod(0o755)
        observe(original)
        run(tool, "--set-rpath", PATH, "--output", edited, original)
        assert run(tool, "--print-rpath", "--print-needed", edited)[0] == b"$ORIGIN/providers\nlibc.so.6\n"
        assert edited.read_bytes()[0x2e0:0x320] == original.read_bytes()[0x2e0:0x320]
        observe(edited, -signal.SIGILL if delta == 0 else 0)
        subprocess.run(["lean", "--run", HERE/"I386Subscriber.lean", original, edited], check=True)

    # With DT_BIND_NOW the old value in puts' JMP_SLOT is dead. Retain that zero physically, too.
    data = bytearray(raw)
    struct.pack_into("<II", data, 0x544+24*8, 24, 0)
    original.write_bytes(data)
    run(tool, "--set-rpath", PATH, "--output", edited, original)
    struct.pack_into("<I", data, 0x644, 0)
    original.write_bytes(data)
    observe(original)
    public = work / "eager-zero"
    refused = sha256(tool.read_bytes()).hexdigest() in SECTION_TRIALS
    run(tool, "--set-rpath", PATH, "--output", public, original, status=int(refused))
    feasible = bytearray(edited.read_bytes())
    struct.pack_into("<I", feasible, 0x644, 0)
    if refused:
        assert not public.exists()
        edited.write_bytes(feasible)
    else:
        assert public.read_bytes() == feasible
        edited = public
    assert run(tool, "--print-rpath", "--print-needed", edited)[0] == b"$ORIGIN/providers\nlibc.so.6\n"
    observe(edited)
    print("eager SET refused, alternative runs" if refused else "public eager SET equals whole independently derived file")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool", type=Path)
    parser.add_argument("--fixed-alias", choices=("refuse", "publish"), default="refuse",
                        help="expected action on the fixed-address RELATIVE/JMP_SLOT overlap (default: refuse)")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-i386-read-") as work:
        check(args.tool.resolve(), Path(work), args.fixed_alias)
