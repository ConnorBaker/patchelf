"""Run the native coordinate-free command and the pinned upstream on linked packages."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import shutil
import struct
import subprocess
import sys

from needed_version import upstream
from needed_wire import ENV, MID, OLD, THEORY, fixture, live, run, tags

COMMAND = THEORY / ".lake/build/bin/patchelf-theory"


def path(file):
    return re.findall(rb"\((?:RPATH|RUNPATH)\).*?\[(.*?)\]", run("readelf", "-dW", file).stdout)


def alias_case(directory, alias):
    src = directory / ("alias-" + alias + ".so")
    code = f'extern int answer(void); int call(void){{return answer();}} int alias(void) __asm__("{alias}"); int alias(void){{return 46;}}'
    run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,--hash-style=both,-rpath,$ORIGIN,--build-id=none",
        "-x", "c", "-", "-L" + str(directory), "-lold", "-o", src, input=code.encode())
    for section in ["dynstr", "dynsym", "dynamic"]:
        run("objcopy", "--dump-section", f".{section}={directory / section}", src, directory / "discard")
    pool = (directory / "dynstr").read_bytes()
    index, = [v for tag, v in struct.iter_unpack("<QQ", (directory / "dynamic").read_bytes()) if tag == 1]
    symbol, = [i for i, *_ in struct.iter_unpack("<IBBHQQ", (directory / "dynsym").read_bytes())
               if pool[i:].split(b"\0", 1)[0] == alias.encode()]
    assert b"box\0" not in pool and symbol == index + OLD.index(alias.encode())
    return src


def call_alias(file, name):
    code = "import ctypes,sys; f=ctypes.CDLL(sys.argv[1]); print(f.call(),getattr(f,sys.argv[2])())"
    return tuple(map(int, run(sys.executable, "-c", code, file, name).stdout.split()))


def object_readers(root):
    """Read the same spelling through a declared object and a zero-size exported handle."""
    src = root / "object.so"
    spare = b":" + b"Q" * 24
    run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,--hash-style=both,--build-id=none,-rpath,$ORIGIN" + spare.decode(),
        "-x", "c", "-", "-L" + str(root), "-lold", "-o", src,
        input=b"extern int answer(void); char observed[10]; int call(void){return answer();} int first(void){return observed[0];}")
    data = bytearray(src.read_bytes())
    base, = struct.unpack_from("<Q", data, 40)
    stride, count = struct.unpack_from("<HH", data, 58)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, base+i*stride) for i in range(count)]
    dynamic, = [s for s in rows if s[1] == 6]
    pool = rows[dynamic[6]]
    index, = [v for k, v in struct.iter_unpack("<QQ", data[dynamic[4]:dynamic[4]+dynamic[5]]) if k == 1]
    original = OLD + b"\0"
    assert data[pool[4]+index:pool[4]+index+len(original)] == original
    handles = []
    for symbols in (s for s in rows if s[1] in (2, 11)):
        names = rows[symbols[6]]
        strings = data[names[4]:names[4]+names[5]]
        for at in range(symbols[4], symbols[4]+symbols[5], 24):
            name, info, _, _, _, size = struct.unpack_from("<IBBHQQ", data, at)
            if strings[name:].split(b"\0", 1)[0] == b"observed":
                assert info == 0x11 and size == len(original)
                struct.pack_into("<HQ", data, at+6, dynamic[6], pool[3]+index)
                handles.append(at)

    assert len(handles) == 2
    untyped = bytearray(data)
    for at in handles:
        untyped[at+4] = 0x10  # GLOBAL/NOTYPE at the same address
        struct.pack_into("<Q", untyped, at+16, 0)
    assert data.count(spare) == 1
    room = data.replace(spare, bytes(len(spare)))
    truncated = bytearray(room)
    ordinal, = [i for i, s in enumerate(rows) if s[1] == 11]
    struct.pack_into("<Q", truncated, base+stride*ordinal+32, 24)
    read = ('import ctypes,sys; f=ctypes.CDLL(sys.argv[1]); print(f.call(), f.first(), flush=True);'
            'p=ctypes.addressof(ctypes.c_char.in_dll(f,"observed"));'
            'sys.stdout.buffer.write(ctypes.string_at(p,10) if sys.argv[2]=="object" else ctypes.string_at(p)+bytes(1))')
    out = root / "object-output"
    for image, fits, kind in [(data, False, "object"), (room, True, "object"), (truncated, False, "object"),
                              (untyped, False, "handle"), (untyped.replace(spare, bytes(len(spare))), True, "handle")]:
        src.write_bytes(image)
        out.write_bytes(b"previous publication")
        assert run(sys.executable, "-c", read, src, kind).stdout == b"31 108\n" + original
        edit = subprocess.run([COMMAND, "--replace-needed", OLD, "box", "--output", out, src], env=ENV, capture_output=True)
        assert (edit.returncode == 0) == fits and not edit.stdout and src.read_bytes() == image, (kind, fits, edit.stderr)
        if fits:
            assert tags(out)[0] == [b"box"] and run(sys.executable, "-c", read, out, kind).stdout == b"79 108\n" + original
        else:
            assert out.read_bytes() == b"previous publication"


def check(work, baseline=None, reference=None):
    if reference is None:
        reference = upstream(work)
    root, source, _, pool, _, _, _ = fixture(work, "A")
    assert b"box" not in pool and live(source)[0] == 31
    for lib in ["box", "call"]:
        shutil.copyfile(root / "libnew.so", root / lib)
    object_readers(root)
    initial = source.read_bytes()
    results = {}
    for tool in [COMMAND, reference]:
        out = root / (tool.name + ".so")
        run(tool, "--replace-needed", OLD, "box", "--output", out, source, umask=0o027)
        assert source.read_bytes() == initial and out.stat().st_mode & 0o777 == 0o750
        assert tags(out)[0] == [b"box", MID, b"box"] and path(out) == path(source) == [b"$ORIGIN"]
        results[tool.name] = live(out)
        assert results[tool.name][0] == 79

    linked = root / "same-inode.so"
    hardlink = root / "other-name.so"
    linked.write_bytes(initial)
    linked.chmod(0o640)
    os.link(linked, hardlink)
    run(COMMAND, "--replace-needed", OLD, "ignored", "--replace-needed", OLD, "box", linked)
    assert hardlink.samefile(linked) and linked.stat().st_mode & 0o777 == 0o640
    assert linked.read_bytes() == (root / (COMMAND.name + ".so")).read_bytes() and live(hardlink)[0] == 79
    before = linked.stat().st_mtime_ns
    run(COMMAND, "--replace-needed", OLD, "other", linked)
    assert linked.stat().st_mtime_ns == before

    overlaps, neighbor = (alias_case(root, name) for name in ["old.so", "so"])
    assert call_alias(overlaps, "old.so") == call_alias(neighbor, "so") == (31, 46)
    before = overlaps.read_bytes()
    result = root / "existing-output"
    result.write_bytes(b"previous publication")
    request = ["--replace-needed", OLD, "box", "--output", result, overlaps]
    if baseline:
        prior = subprocess.run([baseline, *request], env=ENV, capture_output=True)
        assert prior.returncode == 1 and not prior.stdout and result.read_bytes() == b"previous publication"
    run(COMMAND, *request)
    assert overlaps.read_bytes() == before and len(before) == result.stat().st_size
    assert path(result) == path(overlaps) == [b"$ORIGIN"] and tags(result)[0] == [b"box"]
    assert run(reference, "--print-needed", result).stdout == b"box\n"
    assert call_alias(result, "old.so") == (79, 46) and call_alias(overlaps, "old.so") == (31, 46)
    grown = root / "upstream-grown"
    run(reference, "--replace-needed", OLD, "box", "--output", grown, overlaps)
    assert grown.stat().st_size > overlaps.stat().st_size and call_alias(grown, "old.so") == (79, 46)
    raw_name = b"lib\xff"
    shutil.copyfile(root / "libnew.so", os.fsencode(root) + b"/" + raw_name)
    raw_out = os.fsencode(root) + b"/out-\xff"
    run(COMMAND, "--replace-needed", OLD, raw_name, "--output", raw_out, source)
    assert tags(raw_out)[0] == [raw_name, MID, raw_name] and live(raw_out)[0] == 79
    run(COMMAND, "--replace-needed", OLD, "box", neighbor)
    assert tags(neighbor)[0] == [b"box"] and call_alias(neighbor, "so") == (79, 46)
    # The target now already names a live export in the same original pool.
    run(COMMAND, "--replace-needed", OLD, "call", overlaps)
    assert tags(overlaps)[0] == [b"call"] and call_alias(overlaps, "old.so") == (79, 46)
    moved = root.rename(root.with_name("relocated"))
    assert live(moved / hardlink.name)[0] == 79
    print("No-coordinate outputs (call, watched operand byte):", results,
          "Fresh box and resident call preserved old.so; the neighboring so export also survived.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="fixed-routing command predating table growth")
    parser.add_argument("--upstream", type=Path, help="prebuilt C++ reference from this checkout")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-replacement-command-") as tmp:
        check(Path(tmp), args.baseline, args.upstream.resolve() if args.upstream else None)
