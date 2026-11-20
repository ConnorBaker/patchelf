"""Exercise POSIX byte operands through public set/add flags and actual ELF lookup."""
import os
import subprocess
import tempfile
from pathlib import Path

lean = Path(os.environ["PATCHELF_BIN"]).resolve()
tools = [lean]
if os.environ.get("PATCHELF_C_BIN") and Path(os.environ["PATCHELF_C_BIN"]).is_file():
    tools.append(Path(os.environ["PATCHELF_C_BIN"]).resolve())
reader = tools[-1]

with tempfile.TemporaryDirectory(prefix="patchelf-runpath-") as directory:
    root = Path(directory)
    native = root / "native"
    subprocess.run([os.environ.get("CC", "cc"), "-x", "c", "-", "-o", native, "-Wl,-rpath,/original"],
                   input=b"int main(void){return 0;}", check=True)
    operand = root / "operand"
    raw_file = os.fsencode(root) + b"/arg_\xff"
    with open(raw_file, "wb") as f:
        f.write(b"/from_\xfe\n")
    other_file = os.fsencode(root) + b"/arg_\xfe"
    with open(other_file, "wb") as f:
        f.write(b"/second")
    encoded = b"/p\xef\xbf\xbd"
    sources = [native, Path("../../tests/endianness/ppc64/main"), Path("../../tests/no-rpath-prebuild/no-rpath-s390")]
    for index, source in enumerate(sources):
        original = source.read_bytes()
        for tool_index, tool in enumerate(tools):
            def check(label, args, expected, payload=None):
                dest = root / f"{index}-{tool_index}-{label}"
                run = subprocess.run([tool, *args, "--output", dest, source], capture_output=True)
                assert source.read_bytes() == original
                if expected is None:
                    assert run.returncode and not dest.exists(), (label, run.stderr)
                    return
                assert run.returncode == 0, (label, run.stderr)
                got = subprocess.check_output([reader, "--print-rpath", dest])
                assert got == expected + b"\n", (label, got, expected)
                if payload is not None:
                    assert payload + b"\0" in dest.read_bytes(), label
                return dest

            for label, arg in [("ascii", b"/x"), ("empty", b""), ("unicode", "/☃"), ("replacement", encoded),
                               ("invalid", b"/p\xff"), ("invalid-sequence", b"/p\xc0\x80")]:
                check(label, ["--set-rpath", arg], os.fsencode(arg))
            check("last", ["--set-rpath", b"/p\xff", "--set-rpath", b"/p\xfe"], b"/p\xfe")
            check("real-replacement", ["--set-rpath", b"/p\xff", "--set-rpath", encoded], encoded)
            check("raw-name", ["--set-rpath", b"@" + raw_file], b"/from_\xfe\n")
            check("raw-names", ["--set-rpath", b"@" + raw_file, "--set-rpath", b"@" + other_file], b"/second")
            for label, data in [("raw-body", b"/a_\xff\n"), ("file-empty", b""),
                                ("interior-nul", b"/a\0tail_\xfd"), ("first-nul", b"\0tail_\xfe")]:
                operand.write_bytes(data)
                check(label, ["--set-rpath", "@" + str(operand)], data.split(b"\0")[0], data if b"\0" in data else None)
            check("missing", ["--set-rpath", b"@" + raw_file + b".missing"], None)
            check("conflicting-flags", ["--set-rpath", b"/p\xfe", "--add-rpath", b"/p\xff"], None)
            if source == native:
                check("index-after-options", ["--replace-needed", "unreferenced", "unused", "--no-sort",
                                              "--set-rpath", b"/p\xff"], b"/p\xff")
                positional = root / f"position-{tool_index}"
                subprocess.run([tool, source, "--set-rpath", b"/p\xfe", "--output", positional], check=True)
                assert subprocess.check_output([reader, "--print-rpath", positional]) == b"/p\xfe\n"
                check("append", ["--add-rpath", b"/p\xff"], b"/original:/p\xff")
                first = check("first", ["--set-rpath", b"/p\xfe"], b"/p\xfe")
                before = first.read_bytes()
                dest = root / f"appended-{tool_index}"
                subprocess.run([tool, "--add-rpath", b"@" + raw_file, "--output", dest, first], check=True)
                assert subprocess.check_output([reader, "--print-rpath", dest]) == b"/p\xfe:/from_\xfe\n\n"
                assert first.read_bytes() == before
                subprocess.run([dest], check=True)
