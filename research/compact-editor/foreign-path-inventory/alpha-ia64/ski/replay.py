"""Run the real loader and libunwind on a clean simulated IA-64 package root."""
import hashlib
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / "active-storage"))
from terminal_eof import ELF, INTERP, PAGES, RUNPATH, source, terminal, translate


def run(argv, env=None, status=0):
    r = subprocess.run(argv, capture_output=True, env=env or {"LC_ALL": "C", "PATH": os.defpath}, timeout=20)
    assert r.returncode == status, (argv, r.returncode, r.stdout, r.stderr[-1000:])
    return r


def minimum(e):
    return min(p[3] for p in e.ps if p[0] == 1)


def replay(editor, qemu, kit, d):
    root = d / "root"
    for name in ["lib", "usr/lib", "etc", "foo", "bar"]:
        (root / name).mkdir(parents=True)
    for name in ["lib/ld-linux-ia64.so.2", "lib/libc.so.6.1", "usr/lib/libunwind.so.7", "lib/observer.so"]:
        shutil.copyfile(kit / "root" / name, root / name)
    longer = "/lib/ld-linux-aarch64-long.so.1"
    for path in [INTERP, longer]:
        (root / path.lstrip("/")).symlink_to("ld-linux-ia64.so.2")
    x = kit / "x86/usr"
    ski = [qemu, x/"lib64/ld-linux-x86-64.so.2", "--library-path", x/"lib64",
           x/"bin/bskinc", "-noconsole", "-simroot", root, "-forceuser"]
    def guest(f, eager=False, debug=False, status=0):
        env = {"LC_ALL": "C", "PATH": os.defpath}
        if eager: env["LD_BIND_NOW"] = "1"
        if debug: env["LD_DEBUG"] = "bindings"
        return run([*ski, f], env, status)
    old = ELF(source("ia64"))
    inputs = {"stock": old.b, "fixed": terminal(old), "translated": translate(old)}
    corrected = bytearray(inputs["translated"])
    trans = ELF(corrected)
    table = trans.named[".IA_64.unwind"]
    delta = minimum(old) - minimum(trans)
    for pos in range(table[4], table[4]+table[5], 8):
        word, = struct.unpack_from("<Q", corrected, pos)
        struct.pack_into("<Q", corrected, pos, word+delta)
    inputs["adjusted"] = corrected
    for name, raw in inputs.items():
        (d/name).write_bytes(raw)
        (d/name).chmod(0o755)
    flags = ["--page-size", "4096", "--set-interpreter", INTERP, "--set-rpath", RUNPATH]
    run([editor, *flags, "--output", d/"actual", d/"stock"])
    printed = run([editor, "--print-interpreter", "--print-rpath", *flags, "--output", d/"printed", d/"stock"])
    assert printed.stdout == b"/lib/ld-linux-ia64.so.2\n\n" and (d/"actual").read_bytes() == (d/"printed").read_bytes()
    second = ["--page-size", "4096", "--set-interpreter", longer, "--set-rpath", "/bar:/foo:/different-long-path"]
    run([editor, *second, "--output", d/"second", d/"adjusted"])
    (d/"refused").write_bytes(b"preserve")
    err = run([editor, *second, "--output", d/"refused", d/"translated"], status=1)
    assert (d/"refused").read_bytes() == b"preserve"
    print("unadjusted re-edit", err.stderr.decode().strip())
    oracle = run(["readelf", "-uW", d/"stock"]).stdout
    (root/"etc/ld.so.preload").write_text("/lib/observer.so\n")
    for name in ["stock", "actual", "fixed", "translated", "adjusted", "second"]:
        f = d/name
        e = ELF(f.read_bytes())
        v = e.inspect()
        active = e.rows(e.body(".dynamic"))
        assert dict(active)[3] == dict(old.rows(old.body(".dynamic")))[3]
        for n in [".got", ".plt", ".opd", ".init_array", ".fini_array", ".IA_64.pltoff", ".IA_64.unwind_info"]:
            s = old.named[n]
            for page in PAGES:
                assert old.mapped(s[3], s[5], page) == e.mapped(s[3], s[5], page) == old.body(n)
        if name in ["stock", "actual", "fixed"]:
            assert minimum(e) == minimum(old) and e.body(".IA_64.unwind") == old.body(".IA_64.unwind")
            assert run(["readelf", "-uW", f]).stdout == oracle
        else:
            assert minimum(e) == minimum(trans)
        if name != "stock":
            assert v["paths"] == [RUNPATH if name != "second" else second[-1]]
            assert e.body(".interp").rstrip(b"\0") == (longer if name == "second" else INTERP).encode()
        expect = 0 if name == "translated" else 1
        for eager in [False, True]:
            r = guest(f, eager)
            assert r.stdout == f"entry={expect}\nHello world\n".encode(), (name, r.stdout)
        print(name, len(e.b), hashlib.sha256(e.b).hexdigest(), hex(minimum(e)), "programs", len(e.ps), "entry", expect, "lazy/eager")
    (root/"etc/ld.so.preload").unlink()
    (root/"lib/libc.so.6.1").rename(root/"foo/libc.so.6.1")
    shutil.copyfile(root/"foo/libc.so.6.1", root/"bar/libc.so.6.1")
    for directory in ["foo","bar"]:
        for eager in [False, True]:
            f = d/"actual"
            r = guest(f, eager, debug=True)
            main_lines = [line for line in r.stderr.decode().splitlines() if str(f) in line]
            puts, = [i for i, line in enumerate(main_lines) if f"to /{directory}/libc.so.6.1" in line and "`puts'" in line]
            transfer, = [i for i, line in enumerate(main_lines) if "transferring control:" in line]
            assert (puts < transfer) == eager and r.stdout == b"Hello world\n"
            guest(d/"stock", eager, status=127)
        (root/directory/"libc.so.6.1").unlink()
        print(directory, "provider used; lazy puts after transfer; eager before")
    for eager in [False, True]: assert b"libc.so.6.1" in guest(d/"actual", eager, status=127).stderr
    print("withdrawn status 127 in both modes")


if __name__ == "__main__":
    editor, qemu, kit = map(lambda n: Path(n).resolve(), sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="ia64-package-") as work:
        replay(editor, qemu, kit, Path(work))
