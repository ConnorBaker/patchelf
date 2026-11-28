"""Exercise the ordinary command and the file's original loader registration."""
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

wire = runpy.run_path(str(Path(__file__).with_name("dynamic-interpreter-wire.py")))
package, rows, interp = wire["package"], wire["rows"], wire["interp"]


def verify(tool, work):
    src, old, slack, dyn, size_cell = wire["source"](work)
    original = src.read_bytes()
    ip, _, register, width = interp(original)
    term = lambda data, i: data[i:data.index(0, i)]
    name = term(original, size_cell)
    assert name == b"\x13\x01"
    programs, sections = rows(original)
    first = next(p for _, p in programs if p[0] == 1 and p[2] <= ip < p[2] + p[5])
    pointer = first[3] + ip + 16 - first[2]
    syms = next(s for _, s in sections if s[1] == 2)
    strings = sections[syms[6]][1][4]
    symbol = next(i for i in range(syms[4], syms[4]+syms[5], syms[9])
                  if original.startswith(b"_edata\0", strings + struct.unpack_from("<I", original, i)[0]))
    stage = work / "p"
    stage.mkdir()
    provider = stage / package.OLD
    shutil.copy2(work / "build" / package.OLD, provider)
    for label, watched in [("plain", None), ("pointer0", pointer), ("pointer1", pointer+1),
                           ("pointer2", pointer+2), ("pointer3", pointer+3),
                           ("size0", register), ("size2", register+2)]:
        data = bytearray(original)
        if watched is not None:
            struct.pack_into("<BBHQQ", data, symbol+4, 0x11, 0, 0xfff1, watched, 1)
        src.write_bytes(data)
        for explicit in (False, True):
            head = ["--set-execstack"] + (["--set-interpreter", name] if explicit else [])
            path = ["--set-rpath", package.RUNPATH]
            nominal = name if explicit else os.fsencode(old)
            result = None
            for setters in (head+path, path+head):
                out = work / "edited"
                out.write_bytes(b"previous")
                run = subprocess.run([tool, "--print-interpreter", "--print-rpath", *setters, "--output", out, src],
                                     capture_output=True)
                if watched in (pointer, pointer+1, register):
                    assert run.returncode == 1 and out.read_bytes() == b"previous"
                    continue
                assert run.returncode == 0 and run.stdout == os.fsencode(old)+b"\n\n", (label, run)
                final = out.read_bytes()
                if result is not None:
                    assert final == result
                result = final
                _, pos, va, n = interp(final)
                assert n == width and term(final, pos) == nominal and final[pos+n-1] == 0
                assert wire["shared"]["alias"]["named_interp"](final)[1] == nominal+b"\0"
                ph, _ = rows(final)
                owner = next(p for _, p in ph if p[0] == 1 and p[3] <= va < p[3]+p[5])
                assert term(final, owner[2]+va-owner[3]) == name
                assert [p[1]&1 for _, p in ph if p[0] == 0x6474e551] == [1]
                assert [p[3] for _, p in ph if p[0] == 2] == [dyn[3]]
                assert package.path(out) == [package.RUNPATH.encode()]
                changed = term(final, size_cell)
                assert changed != name
                out.chmod(0o755)
                alias = os.path.join(os.fsencode(work), nominal)
                for policy in ({}, {"LD_BIND_NOW":"1"}, None):
                    if policy is None:
                        provider.rename(stage / "removed")
                    os.symlink(b"/lib/ld-linux-aarch64.so.1", alias)
                    try:
                        run = subprocess.run([out, name, changed, nominal], cwd=work,
                                             env=package.ENV | (policy or {}), capture_output=True)
                        if policy is None:
                            assert run.returncode == 127 and os.fsencode(package.OLD) in run.stderr
                        else:
                            run.check_returncode()
                            zlib, value, reads = run.stdout.decode().splitlines()
                            version, actual = value.split(" ",1)
                            assert Path(zlib).samefile(package.ZLIB) and Path(actual).samefile(provider)
                            assert version == "1.3.2" and tuple(map(int,reads.split())) == (1,0,slack,width)
                    finally:
                        if os.path.lexists(alias):
                            os.unlink(alias)
                        if policy is None:
                            (stage / "removed").rename(provider)
            print(label, explicit, "refused" if result is None else (len(result), hex(va)))


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-launch-meaning.") as root:
        verify(Path(sys.argv[1]).resolve(), Path(root))
