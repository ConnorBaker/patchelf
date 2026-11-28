"""Distinguish i386 loader setup, code reached by the lazy path, and an explicit application read."""
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import signal
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE / "i386-startup.py"))
run = fixture["run"]
PATH = "$ORIGIN/providers"
SECTION_TRIALS = {
    "bc4dccbdde92f1cb598baaeb88aa0da6d336a4d98c14fd41bc235f0b4b549e98",
    "ca87282041312cd8936f0b67582e17322e76cb80935a245a6b0332156e34fe63",
}


def check(tool, work):
    qemu, guest, _, library = fixture["guest_kit"](work)
    providers = work / "providers"
    providers.mkdir()
    (providers / "libc.so.6").symlink_to(library)
    stock = fixture["FIXTURES"] / "no-rpath-i386"
    raw = stock.read_bytes()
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
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-i386-read-") as work:
        check(Path(sys.argv[1]).resolve(), Path(work))
