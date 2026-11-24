"""Compare the option-argument reader through an actual moved GNU package."""
import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile

arg = argparse.ArgumentParser()
arg.add_argument("package_harness", type=Path)
arg.add_argument("upstream", type=Path)
arg.add_argument("previous", type=Path)
arg.add_argument("candidate", type=Path)
opt = arg.parse_args()
spec = importlib.util.spec_from_file_location("raw_package", opt.package_harness)
pkg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pkg)
with tempfile.TemporaryDirectory() as temp:
    root = os.fsencode(temp)
    base = root + b"/package"
    app = pkg.package(base)
    payload = pkg.ORIGIN + pkg.RAW
    large = payload + (b":missing" * 11500)
    for title, contents in [(b"file-\xff", payload), (b"empty", b""), (b"large", large)]:
        with open(root + b"/" + title, "wb") as file:
            file.write(contents)
    denied = root + b"/denied-\xff"
    Path(os.fsdecode(denied)).touch(mode=0)
    fifo = root + b"/fifo-\xff"
    os.mkfifo(fifo)
    exe = {}
    for label, tool in [("upstream", opt.upstream), ("previous", opt.previous), ("candidate", opt.candidate)]:
        def call(*args, **kw):
            return subprocess.run([tool.resolve(), *args], cwd=b"/", env=pkg.env,
                                  capture_output=True, timeout=12, **kw)
        outputs = {}
        for kind in ("file-\udcff", "empty", "large", "fifo", "pipe", "regular-stdin"):
            dest = base + f"/{label}-{kind}".encode(errors="surrogateescape")
            name = root + b"/" + os.fsencode(kind)
            if kind == "fifo": name = fifo
            if kind in ("pipe", "regular-stdin"): name = b"/dev/stdin"
            args = ["--print-rpath", "--set-rpath", b"@" + name, "--output", dest, app]
            if kind == "fifo":
                # Retry until the reader opens the FIFO. Closing the writer gives
                # the previous EOF-based reader a chance to finish too.
                from concurrent.futures import ThreadPoolExecutor
                from time import monotonic, sleep
                import errno
                def send():
                    deadline = monotonic() + 9
                    while True:
                        try:
                            fd = os.open(name, os.O_WRONLY | os.O_NONBLOCK)
                            break
                        except OSError as e:
                            if e.errno != errno.ENXIO or monotonic() >= deadline: raise
                            sleep(.005)
                    try:
                        try: os.write(fd, payload)
                        except BrokenPipeError: pass
                    finally: os.close(fd)
                with ThreadPoolExecutor(1) as pool:
                    writer = pool.submit(send)
                    result = call(*args)
                    writer.result()
            elif kind == "pipe":
                reader, writer = os.pipe()
                with os.fdopen(writer, "wb") as out: out.write(payload)
                with os.fdopen(reader, "rb") as stdin:
                    result = call(*args, stdin=stdin)
                    assert stdin.read() == (b"" if label == "previous" else payload)
            elif kind == "regular-stdin":
                with open(root + b"/file-\xff", "rb") as stdin:
                    result = call(*args, stdin=stdin)
            else:
                result = call(*args)
            assert result.returncode == 0 and result.stdout == b"$ORIGIN/old\n", (label,kind,result)
            path = call("--print-rpath",dest).stdout
            wanted = large if kind=="large" else (b"" if kind=="empty" or
                (kind in ("pipe","fifo") and label!="previous") else payload)
            assert path == wanted+b"\n", (label,kind,len(path),path[:32])
            outputs[os.path.basename(dest)] = 37 if wanted else 127
            print(label,kind.encode(errors="backslashreplace"),len(wanted),outputs[os.path.basename(dest)])
        exe.update(outputs)
        for name, op, reason in [(root+b"/missing-\xff", b"getting info about", b"No such file or directory"),
                                  (root, b"reading", b"Is a directory"),
                                  (denied, b"opening", b"Permission denied"),
                                  (b"/sys/devices/system/cpu/online", b"reading", b"Success")]:
            target = base + b"/existing-output"
            with open(target,"wb") as file: file.write(b"untouched")
            result = call("--print-rpath","--set-rpath",b"@"+name,"--output",target,app)
            if label == "previous" and name.startswith(b"/sys/"):
                assert result.returncode == 0
                continue
            assert result.returncode == 1 and not result.stdout
            assert open(target,"rb").read()==b"untouched"
            if label != "previous" or b"missing" in name:
                assert result.stderr == b"patchelf: "+op+b" '"+name+b"': "+reason+b"\n",(label,result)
            print(label, "error", os.fsencode(name).replace(root,b"TEMP"),result.stderr.replace(root,b"TEMP"))
        if label != "previous":
            result = call("--rename-dynamic-symbols", root, "--set-rpath",
                          "@/sys/devices/system/cpu/online", "--output", target, app)
            reason = b"Is a directory" if label == "upstream" else b"Success"
            assert result.returncode == 1 and result.stdout == b""
            assert result.stderr == b"patchelf: reading '/sys/devices/system/cpu/online': "+reason+b"\n"
            assert Path(os.fsdecode(target)).read_bytes() == b"untouched"
            print(label,"short read after directory map",result.stderr)
        # The raw-handle opener is also used by provider inspection during SHRINK.
        # One unused directory and one with the actual provider distinguish pruning.
        path = root + b"/unused:" + base + b"/" + pkg.RAW
        dest = base + b"/header-" + label.encode()
        assert call("--set-rpath", path, "--output", dest, app).returncode == 0
        assert call("--shrink-rpath",dest).returncode == 0
        assert call("--print-rpath",dest).stdout == base+b"/"+pkg.RAW+b"\n"
        pkg.run(dest,code=37)
    os.rename(base, base+b"-moved")
    for name,status in exe.items():
        moved = subprocess.run([base+b"-moved/"+name], cwd=b"/", env=pkg.env,
                               capture_output=True, timeout=12)
        assert moved.returncode == status, (name, moved.returncode, moved.stderr)
        if status == 127:
            assert pkg.LIB + b": cannot open shared object file" in moved.stderr, moved.stderr
    print("moved:",len(exe),"actual package executions")
