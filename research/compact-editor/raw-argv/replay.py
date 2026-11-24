"""Use POSIX byte argv all the way to exec, without a shell."""
import argparse
import errno
import hashlib
import os
import shutil
import subprocess as sp
import tempfile
import time
from pathlib import Path

RAW = b"dir\xff"
TEXT = b"dir\xef\xbf\xbd"
LIB = b"libraw_arg_provider.so"
ORIGIN = b"$ORIGIN/"
env = dict(os.environ, LC_ALL="C")
for key in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "PATCHELF_DEBUG"):
    env.pop(key, None)


def run(*args, code=0, data=None):
    p = sp.run(args, input=data, capture_output=True, cwd="/", env=env, timeout=15)
    assert p.returncode == code, (args, p.returncode, p.stderr)
    return p.stdout


def package(base):
    os.mkdir(base)
    for sub, value in ((b"old", 17), (RAW, 37), (TEXT, 53)):
        directory = os.path.join(base, sub)
        os.mkdir(directory)
        run("cc", "-fuse-ld=bfd", "-shared", "-fPIC", "-x", "c", "-",
            b"-Wl,-soname," + LIB, "-o", os.path.join(directory, LIB),
            data=f"int picked(void) {{return {value};}}".encode())
    app = base + b"/original"
    run("cc", "-fuse-ld=bfd", "-no-pie", "-x", "c", "-", b"-L" + base + b"/old",
        b"-l:" + LIB, b"-Wl,-z,now,--enable-new-dtags,-rpath,$ORIGIN/old", "-o", app,
        data=b"extern int picked(void); int main(void){return picked();}")
    run(app, code=17)
    return app


def exercise(tool, mode, scratch):
    base = os.fsencode(scratch) + b"/package"
    app = package(base)
    read = lambda flag, file: run(tool, flag, file).removesuffix(b"\n")
    outputs = []
    for i, supplied in enumerate((RAW, TEXT)):
        payload = ORIGIN + supplied
        response = os.fsencode(scratch) + b"/payload"
        with open(response, "wb") as f:
            f.write(payload)
        for indirect, operand in enumerate((payload, b"@" + response)):
            refused = mode == "qualified" and not indirect and supplied == RAW
            result = ORIGIN + (TEXT if mode in ("selected", "baseline") and not indirect else supplied)
            for printing in (False, True):
                dst = base + f"/app{i}{indirect}{int(printing)}".encode()
                opts = ["--print-rpath"] if printing else []
                out = run(tool, *opts, "--set-rpath", operand, "--output", dst, app,
                          code=int(refused))
                if refused:
                    assert not out and not os.path.exists(dst)
                    continue
                assert out == (ORIGIN + b"old\n" if printing else b""), (mode, out)
                assert read("--print-rpath", dst) == result, (mode, result, dst)
                value = 37 if result == ORIGIN + RAW else 53
                run(dst, code=value)
                outputs.append((os.path.basename(dst), value))
                if printing:
                    assert Path(os.fsdecode(dst)).read_bytes() == Path(os.fsdecode(dst[:-1] + b"0")).read_bytes()
            lib = base + b"/old/" + LIB
            dst = base + b"/soname.so"
            run(tool, "--set-soname", operand, "--output", dst, lib, code=int(refused))
            if not refused:
                assert read("--print-soname", dst) == result
            if os.path.exists(dst):
                os.unlink(dst)
    # Positional lookup, option-file lookup, and output paths are independent of the ELF payload.
    for sub in (RAW, TEXT):
        filename = base + b"/app-" + sub
        shutil.copyfile(base + (b"/app010" if sub == RAW else b"/app100"), filename)
        with open(base + b"/payload-" + sub, "wb") as f:
            f.write(ORIGIN + sub)
    for arg, flag in ((base + b"/app-" + RAW, "file"), (b"@" + base + b"/payload-" + RAW, "@file")):
        if flag == "file":
            command = (tool, "--print-rpath", arg)
        else:
            command = (tool, "--set-rpath", arg, "--output", base + b"/by-file", app)
        reply = run(*command, code=int(mode == "qualified"))
        if mode != "qualified":
            found = reply.removesuffix(b"\n") if flag == "file" else read("--print-rpath", base + b"/by-file")
            assert found == ORIGIN + (TEXT if mode in ("selected", "baseline") else RAW)
    dest = base + b"/new-" + RAW
    run(tool, "--set-rpath", ORIGIN + b"old", "--output", dest, app, code=int(mode == "qualified"))
    assert os.path.exists(dest) == (mode in ("upstream", "positive"))
    assert os.path.exists(base + b"/new-" + TEXT) == (mode in ("selected", "baseline"))
    # --output @file is a distinct boundary: text argv but binary file content.
    destination_arg = base + b"/destination"
    raw_dest = base + b"/from-response-" + RAW
    with open(destination_arg, "wb") as f:
        f.write(raw_dest)
    run(tool, "--output", b"@" + destination_arg, app, code=int(mode not in ("upstream", "positive")))
    assert os.path.exists(raw_dest) == (mode in ("upstream", "positive"))
    run(tool, "--help", b"unconsumed\xff", code=int(mode == "qualified"))
    # These old and new libraries all resolve in the same RUNPATH and share a source.
    # Deliberately use bytes that cannot be expressed by a Unicode argv.
    renamed = b"libraw_arg_provider_\xff.so"
    replaced = b"libraw_arg_provider_\xef\xbf\xbd.so"
    for name in (renamed, replaced):
        os.link(base + b"/old/" + LIB, base + b"/old/" + name)
    libc = run("cc", "-print-file-name=libc.so.6").strip()
    assert os.path.isfile(libc), libc
    os.symlink(libc, base + b"/old/libc.so.6")
    for keep in (False, True):
        dst = base + b"/renamed"
        opts = ["--no-clobber-old-sections"] if keep else []
        if mode == "selected" and keep:
            assert run(tool, *opts, "--print-needed", "--no-default-lib", "--replace-needed", LIB, renamed, "--output", dst, app, code=1).splitlines()[0] == LIB
            continue
        if mode == "qualified":
            run(tool, *opts, "--print-needed", "--no-default-lib", "--replace-needed", LIB,
                renamed, "--output", dst, app, code=1)
            continue
        printed = run(tool, *opts, "--print-needed", "--no-default-lib", "--replace-needed",
                      LIB, renamed, "--output", dst, app)
        listing = run(tool, "--print-needed", dst).splitlines()
        assert printed.splitlines()[0] == LIB, printed
        assert listing[0] == (replaced if mode in ("selected", "baseline") else renamed), listing
        assert b"NODEFLIB" in run("readelf", "-dW", dst)
        run(dst, code=17)
        os.unlink(dst)
    # Exercise the filename error handler and actual byte stream for raw operands.
    absent = base + b"/absent-" + RAW
    actual_label = base + b"/absent-" + (TEXT if mode in ("selected", "baseline") else RAW)
    for cmd, prefix, suffix in (
        (["--print-rpath", absent], b"getting info about '", b"': No such file or directory"),
        (["--set-rpath", b"@" + absent, app], b"getting info about '", b"': No such file or directory"),
        (["--rename-dynamic-symbols", absent, app], b"Cannot open map file ", b": No such file or directory"),
    ):
        p = sp.run([tool, *cmd], capture_output=True, env=env)
        assert p.returncode == 1 and not p.stdout
        expected = b"patchelf: " + prefix + actual_label + suffix + b"\n"
        assert p.stderr == (b"patchelf: command line argument is not UTF-8\n" if mode == "qualified" else expected), p.stderr
    if mode in ("positive", "upstream"):
        input_name, output_name = base + b"/app-" + RAW, base + b"/debug-" + RAW
        debug = sp.run([tool, "--debug", "--set-rpath", ORIGIN + b"old", "--output",
                        output_name, input_name], capture_output=True, env=env)
        assert debug.returncode == 0 and not debug.stdout
        assert b"patching ELF file '" + input_name + b"'" in debug.stderr, debug.stderr
        assert b"writing " + output_name in debug.stderr, debug.stderr
        assert read("--print-rpath", output_name) == ORIGIN + b"old"
    for sub, target in ((RAW, b"raw_pick"), (TEXT, b"text_pick")):
        with open(base + b"/map-" + sub, "wb") as f:
            f.write(b"picked " + target + b"\n")
    if mode != "qualified":
        run(tool, "--rename-dynamic-symbols", base + b"/map-" + RAW, "--output",
            base + b"/mapped.so", base + b"/old/" + LIB)
        nm = run("nm", "-D", base + b"/mapped.so")
        wanted = b"text_pick" if mode in ("selected","baseline") else b"raw_pick"
        assert b" " + wanted + b"\n" in nm, nm
    # Recover actual open versus write errors at public output.
    full = base + b"/full-" + RAW
    if os.path.exists(b"/dev/full"):
        os.symlink(b"/dev/full", full)
        for path, diag in ((absent + b"/out", b"open: No such file or directory"),
                           (full, b"write: No space left on device")):
            if mode not in ("upstream", "positive"):
                continue
            got = sp.run([tool, "--output", path, app], capture_output=True, env=env)
            assert got.returncode == 1 and got.stderr == b"patchelf: " + diag + b"\n", got.stderr
    # Ordinary zero-size metadata does not imply an empty file stream.
    if mode in ("positive", "upstream"):
        from concurrent.futures import ThreadPoolExecutor
        fifo = base + b"/response-fifo-" + RAW
        os.mkfifo(fifo)
        def write_payload():
            deadline = time.monotonic() + 8
            while True:
                try:
                    fd = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
                    break
                except OSError as e:
                    if e.errno != errno.ENXIO or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.01)
            with os.fdopen(fd, "wb", buffering=0) as f:
                f.write(ORIGIN)
                f.write(RAW)
        with ThreadPoolExecutor(1) as workers:
            writer = workers.submit(write_payload)
            run(tool, "--set-rpath", b"@" + fifo, "--output", base + b"/fifo-app", app)
            try:
                writer.result(timeout=10)
            except BrokenPipeError:
                assert mode == "upstream"
        fifo_read = read("--print-rpath", base + b"/fifo-app")
        if mode == "upstream":
            assert fifo_read == b"", fifo_read
        else:
            assert fifo_read == ORIGIN + RAW, fifo_read
            run(base + b"/fifo-app", code=37)
    moved = base + b"-moved"
    os.rename(base, moved)
    for dst, value in outputs:
        run(moved + b"/" + dst, code=value)
    os.unlink(moved + b"/" + RAW + b"/" + LIB)
    for dst, value in outputs:
        run(moved + b"/" + dst, code=127 if value == 37 else value)
    print(mode, hashlib.sha256(tool.read_bytes()).hexdigest(), "relocated statuses", [v for _, v in outputs],
          "raw provider removal, soname, file/@file/output selection verified")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("selected", "upstream", "qualified", "positive", "baseline"):
        p.add_argument("--" + name, type=Path, required=name in ("selected","upstream"))
    for mode, binary in vars(p.parse_args()).items():
        if binary:
            with tempfile.TemporaryDirectory(prefix="patchelf-argv-consumer.") as tmp:
                exercise(binary.resolve(), mode, tmp)
