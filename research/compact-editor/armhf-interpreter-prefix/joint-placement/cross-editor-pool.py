"""Feed alternative first-RUNPATH representatives to the same pinned upstream NEEDED edit."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import resource
import runpy
import shutil
import signal
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "theory/tests"))
import first_runpath as package

page = runpy.run_path(str(HERE / "in-page-pool.py"))
table = page["symbols"]["table"]
request = page["eof"]["REQUEST"]
publish = page["eof"]["publish"]


def replace(upstream, source, old, new, *, abort=False, trace=()):
    output = source.with_name(source.name + "-" + new)
    cmd = [upstream, *(["--debug"] if trace else []), "--replace-needed", old, new, "--output", output, source]
    result = subprocess.run(cmd, capture_output=True, env=package.ENV)
    assert all(message in result.stderr for message in trace), result.stderr
    print(source.name, sha256(source.read_bytes()).hexdigest(), new, end=" -> ")
    if abort:
        assert result.returncode == -signal.SIGABRT and not output.exists(), result
        assert b"lastReplaced + 1 < shdrs.size()" in result.stderr, result.stderr
        print("SIGABRT: lastReplaced + 1 < shdrs.size()")
        return
    assert result.returncode == 0, result.stderr
    before = package.run(upstream, "--print-needed", source).stdout.splitlines()
    after = package.run(upstream, "--print-needed", output).stdout.splitlines()
    assert old.encode() in before and after == [new.encode() if s == old.encode() else s for s in before]
    assert package.path(source) == package.path(output)
    print(sha256(output.read_bytes()).hexdigest())
    return output


def amd64(work, first, upstream, qemu, loader, libc):
    source = work / "original"
    shutil.copy2(ROOT / "tests/no-rpath-prebuild/no-rpath-amd64", source)
    old, new = "libc.so.6", "librenamed-c.so.6"
    root = work / "guest"
    for name, target in [("lib64/ld-linux-x86-64.so.2", loader), ("foo/" + new, libc), ("foo/" + old, libc)]:
        dest = root / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.symlink_to(target)
    comment = table(source)[-1][".comment"][1]
    eof = publish(first, source, work / "eof", request)
    page["place"](source, work / "expected", source.stat().st_size)
    assert eof.read_bytes() == (work / "expected").read_bytes()
    replace(upstream, eof, old, new, abort=True)
    replace(upstream, eof, old, "bc.so.6", abort=True,
            trace=(b"reusing suffix", b"replacing .gnu.version_r entry", b"resizing string section .dynstr"))
    inputs = [source, publish(first, source, work / "resident", old),
              publish(upstream, source, work / "upstream-first", request)]
    for name, cut in [("before-comment", comment[4]), ("after-comment", comment[4] + comment[5])]:
        page["place"](source, work / name, cut)
        inputs.append(work / name)
    calls = []
    for file in inputs:
        output = replace(upstream, file, old, new)
        assert b"File: " + new.encode() + b" " in package.run("readelf", "-VW", output).stdout
        guest = [qemu, "-L", root]
        if file in inputs[:2]:
            guest += ["-E", "LD_LIBRARY_PATH=/foo"]
        for binary, name in [(file, old), (output, new)]:
            assert package.run(*guest, binary).stdout == b"Hello world\n"
            assert f"{name} => /foo/{name}".encode() in package.run(*guest, loader, "--list", binary).stdout
        calls.append([*guest, output])
    (root / "foo" / new).unlink()
    for call in calls:
        missing = subprocess.run(call, env=package.ENV, capture_output=True)
        assert missing.returncode == 127 and new.encode() in missing.stderr


def aarch64(work, first, upstream, zlib):
    original = package.build(work, zlib)
    old, new = package.OLD, package.NEW
    p = work / "p"
    p.mkdir()
    for name in [old, new]:
        shutil.copy2(work / name, p / name)
    lib = ctypes.CDLL(str(zlib))
    lib.zlibVersion.restype = ctypes.c_char_p
    version = lib.zlibVersion().decode()
    eof = publish(first, original, work / "eof", package.RUNPATH)
    suffix = "probe.so.1"
    (p / suffix).symlink_to(p / old)
    package.execute(replace(upstream, eof, old, suffix), p / suffix, zlib, version)
    data, width, endian, directory, stride, _, sections = table(eof)
    i, strings = sections[".shstrtab"]
    assert (width, endian, strings[2], strings[8]) == (8, "<", 0, 1)
    assert sections[".dynstr"][1][4] == original.stat().st_size
    extra = bytearray(data + data[strings[4]:strings[4] + strings[5]])
    positive = replace(upstream, original, old, new)
    baseline = subprocess.run([positive], env={**package.ENV, "LD_LIBRARY_PATH": str(p)}, capture_output=True)
    assert baseline.returncode == 0 and str(p / new).encode() in baseline.stdout, baseline
    for name in ["eof", "orphan", "transport"]:
        source = work / name
        if name == "transport":
            struct.pack_into("<Q", extra, directory + i * stride + 24, len(data))
        if name != "eof":
            source.write_bytes(extra)
            source.chmod(0o755)
        assert table(source)[-1].keys() == sections.keys()
        package.execute(source, p / old, zlib, version)
        output = replace(upstream, source, old, new, abort=name != "transport")
    package.execute(output, p / new, zlib, version)
    (p / new).unlink()
    package.unavailable(output, new)
    package.execute(source, p / old, zlib, version)


if __name__ == "__main__":
    arch, *args = sys.argv[1:]
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-cross-editor-") as tmp:
        {"amd64": amd64, "aarch64": aarch64}[arch](Path(tmp), *(Path(a).resolve() for a in args))
