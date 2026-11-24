"""Exercise the actual SH4 command and real GNU package lookup on two programs."""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "active-storage"))
from terminal_eof import ELF, INTERP, PAGES, RUNPATH, digest, source


def check(args, cwd, code=0):
    result = subprocess.run(args, cwd=cwd, env={"PATH": os.defpath, "LC_ALL": "C"},
                            capture_output=True, timeout=30)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result


def replay(a, d):
    check(["bash", HERE / "make.sh", a.tools], d)
    root = d / "root"
    for name in ["lib", "foo", "bar"]:
        (root / name).mkdir(parents=True)
    for name in ["libc.so.6", "ld-linux.so.2"]:
        shutil.copyfile(a.tools / "usr/sh4-linux-gnu/lib" / name, root / "lib" / name)
    (root / INTERP.lstrip("/")).symlink_to("ld-linux.so.2")
    shutil.copyfile(d / "observer.so", root / "lib/observer.so")
    (d / "official").write_bytes(source("sh4"))
    (d / "official").chmod(0o755)
    for name in ["baseline", "candidate", "qemu"]:
        print(name, digest(getattr(a, name).read_bytes()))
    for name in ["ld-linux.so.2", "libc.so.6"]:
        print(name, digest((root / "lib" / name).read_bytes()))
    flags = ["--page-size", "4096", "--set-interpreter", INTERP, "--set-rpath", RUNPATH]
    for name in ["official", "independent", "tagged"]:
        src, out = d / name, d / (name + "-out")
        old = ELF(src.read_bytes())
        sentinel = d / "refused"
        sentinel.write_bytes(b"intact")
        refusal = check([a.baseline, *flags, "--output", sentinel, src], d, 1)
        assert b"uninspected interpreter memory readers" in refusal.stderr and sentinel.read_bytes() == b"intact"
        check([a.candidate, *flags, "--output", out, src], d)
        printed = check([a.candidate, "--print-interpreter", "--print-rpath", *flags, "--output", d/"printed", src], d)
        assert printed.stdout == old.body(".interp").rstrip(b"\0") + b"\n\n"
        assert (d / "printed").read_bytes() == out.read_bytes()
        new = ELF(out.read_bytes())
        before, after = old.inspect(), new.inspect()
        assert before["paths"] == [] and after["paths"] == [RUNPATH]
        assert new.body(".interp") == INTERP.encode() + b"\0"
        assert before["symbols"] == after["symbols"] and before["needed"] == after["needed"]
        assert new.rows(new.body(".dynamic"))[-1] == (29, len(old.body(".dynstr")))
        for section in [".got", ".plt", ".rela.dyn", ".rela.plt"]:
            s = old.named[section]
            for page in PAGES:
                assert new.mapped(s[3], s[5], page) == old.mapped(s[3], s[5], page) == old.body(section)
        print(name, old.read("I", 36)[0], len(old.b), digest(old.b), len(new.b), digest(new.b),
              "phdrs", len(old.ps), len(new.ps))
        for bind in ["lazy", "now"]:
            q = [a.qemu, "-L", root]
            if bind == "now":
                q += ["-E", "LD_BIND_NOW=1"]
            if name == "official":
                want = (b"hooks=11 puts=1" if bind == "lazy" else b"hooks=00 puts=0") + b" debug=1\nHello world\n"
                for app in [src, out]:
                    assert check([*q, app], d).stdout == b"Hello world\n"
                    assert check([*q, "-E", "LD_PRELOAD=/lib/observer.so", app], d).stdout == want
                print(name, bind, want.decode().strip().replace("\n", " / "))
            else:
                for app in [src, out]:
                    assert b"libpackage.so" in check([*q, app], d, 127).stderr
                for directory, provider in [("foo", "v13"), ("bar", "v31")]:
                    shutil.copyfile(d / provider / "libpackage.so", root / directory / "libpackage.so")
                check([*q, src], d, 127)
                for directory, score in [("foo", 28), ("bar", 46)]:
                    check([*q, "-E", "LD_LIBRARY_PATH=/" + directory, src], d, score)
                    check([*q, out], d, score)
                    (root / directory / "libpackage.so").unlink()
                assert b"libpackage.so" in check([*q, out], d, 127).stderr
                print(name, bind, "both=28 second=46 neither=127 original-without-path=127")
    refused = check([a.candidate, "--set-rpath", "/foo", "--output", sentinel, root/"lib/libc.so.6"], d, 1)
    assert sentinel.read_bytes() == b"intact"
    print("glibc DSO", refused.stderr.decode().strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["baseline", "candidate", "qemu", "tools"]:
        parser.add_argument(name, type=lambda p: Path(p).resolve())
    with tempfile.TemporaryDirectory(prefix="patchelf-sh4-") as temp:
        replay(parser.parse_args(), Path(temp))
