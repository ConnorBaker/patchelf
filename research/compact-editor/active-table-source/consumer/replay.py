"""Observe program-header origins through two real consumers and edit both packages."""
from pathlib import Path
import argparse
import ctypes
import hashlib
import json
import os
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PACKAGE = ROOT / "research/compact-editor/raw-argv/x86-host/upstream-scripts"
PNG = Path("/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16")
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
SELECTED = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
PH = struct.Struct("<II6Q")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, check=True):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
    return subprocess.run(args, check=check, capture_output=True, env=env | {"LC_ALL": "C"})


def headers(data):
    off, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    assert data[:6] == b"\x7fELF\x02\x01" and stride == PH.size
    return off, [PH.unpack_from(data, off + i * stride) for i in range(count)]


def dso(file):
    dl = ctypes.CDLL(None)
    handle = ctypes.CDLL(str(file))
    dl.dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    link_map, phdr = ctypes.c_void_p(), ctypes.c_void_p()
    assert dl.dlinfo(handle._handle, 2, ctypes.byref(link_map)) == 0  # RTLD_DI_LINKMAP
    count = dl.dlinfo(handle._handle, 11, ctypes.byref(phdr))  # RTLD_DI_PHDR
    data = file.read_bytes()
    off, rows = headers(data)
    size = PH.size * count
    assert count == len(rows) and ctypes.string_at(phdr.value, size) == data[off:off + size]
    base = ctypes.c_size_t.from_address(link_map.value).value
    maps = Path("/proc/self/maps").read_text().splitlines()
    for line in maps:
        interval, _, offset, _, inode, *name = line.split()
        start, stop = [int(n, 16) for n in interval.split("-")]
        if start <= phdr.value and phdr.value + size <= stop:
            backed = int(inode) == file.stat().st_ino and name == [str(file)]
            if backed:
                assert int(offset, 16) + phdr.value - start == off
            owners = [p for p in rows if p[0] == 1 and p[2] <= off and off + size <= p[2] + p[5]]
            return {"file": off, "rows": count, "table_sha256": sha(data[off:off + size]),
                    "phdr_relative": phdr.value - base if backed else None, "file_mapping": backed,
                    "nominal_owners": len(owners), "declared": sum(p[0] == 6 for p in rows),
                    "png_version": handle.png_access_version_number()}
    raise AssertionError("the full table needs one process mapping in this control")


def transpose(data, kind):
    old, rows = headers(data)
    size = len(rows) * PH.size
    idx = max((i for i, p in enumerate(rows) if p[0] == 1), key=lambda i: rows[i][2])
    tail = rows[idx]
    assert tail[5] == tail[6] and not any(p[0] == 6 for p in rows)
    at = (len(data) + 7) // 8 * 8
    if kind == "copy":
        at = (at + 65535) // 65536 * 65536 + 4096
    elif kind == "nominal":
        end = at + size - tail[2]
        rows[idx] = (*tail[:5], end, end, tail[7])
    else:
        assert kind == "rounded" and at + size <= (tail[2] + tail[5] + 4095) // 4096 * 4096
    out = bytearray(data.ljust(at, b"\x00"))
    out.extend(b"".join(PH.pack(*p) for p in rows))
    struct.pack_into("<Q", out, 32, at)
    assert data[old:old + size] == out[old:old + size]
    return out


def observe(file):
    return json.loads(run(sys.executable, __file__, "--dso", file).stdout)


def named_cache(data):
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    sec = struct.Struct("<II4QII2Q")
    table = [sec.unpack_from(data, header[5] + i * header[10]) for i in range(header[11])]
    names = table[header[12]]
    pool = data[names[4]:names[4] + names[5]]
    hits = [s for s in table if pool[s[0]:].split(b"\0", 1)[0] == b".note.nixos.ldcache"]
    s, = hits
    namesz, size, tag = struct.unpack_from("<III", data, s[4])
    assert namesz == 6 and tag == 0x63a86cb6
    return data[s[4] + 20:s[4] + 20 + size]


def png(w, tool, cpp, candidate=None):
    cached, short = w / "cached.so", w / "short.so"
    run(cpp, "--build-resolution-cache", "--output", cached, PNG)
    path = run(tool, "--print-rpath", cached).stdout.decode().strip().split(":")[1]
    run(tool, "--no-clobber-old-sections", "--allowed-rpath-prefixes", path, "--shrink-rpath", "--output", short, cached)
    before = short.read_bytes()
    assert len(headers(before)[1]) == 9
    pixel = w / "pixel.png"
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                    "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    notes = runpy.run_path(str(ROOT / "editor/tests/resolution_note.py"))["NOTES"]
    (w / "notes.h").write_text(notes)
    reader = w / "pixel-reader"
    run("cc", "-O2", "-I", w, ROOT / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d/png-reader.c",
        "-ldl", "-o", reader)
    def pixel_lines(file):
        lines = run(reader, file, pixel).stdout.decode().splitlines()
        assert "pixel 112233ff" in lines
        return lines

    def observe_cache(file):
        raw = file.read_bytes()
        desc = named_cache(raw)
        assert sha(desc) == "f70f7abc7f0885677ca650956967364143fdb044b8bba184d2227413697d66a0"
        assert [s[6:] for s in pixel_lines(file) if s.startswith("cache ")] == [desc.hex()]
        assert run(tool, "--print-rpath", file).stdout == (path + "\n").encode()
        return {"output": sha(raw), "reader": observe(file), "descriptor": sha(desc),
                "descriptor_size": len(desc), "pixel": "112233ff"}

    editors = {"lean": tool, "cpp": cpp}
    if candidate:
        editors["candidate"] = candidate
    records = {}
    for family, original in (("build", short), ("compound", cached)):
        records[family] = {}
        for kind in ("original", "nominal", "rounded", "copy"):
            source = w / (kind + ".so")
            source.write_bytes(original.read_bytes() if kind == "original" else transpose(original.read_bytes(), kind))
            initial = observe(source)
            assert ("pixel 112233ff" in pixel_lines(source))
            assert initial["png_version"] == 10659 and initial["file_mapping"] == (kind != "copy")
            assert initial["nominal_owners"] == (kind in ("original", "nominal"))
            initialpath = run(tool, "--print-rpath", original).stdout
            assert run(tool, "--print-rpath", source).stdout == initialpath
            result = {"initial": initial, "source_sha256": sha(source.read_bytes()), "commands": {}}
            prefix = [] if family == "build" else ["--no-clobber-old-sections", "--allowed-rpath-prefixes", path, "--shrink-rpath"]
            for label, editor in editors.items():
                dest = w / "built.so"
                def command(print_first):
                    dest.write_bytes(b"untouched")
                    argv = ["--print-rpath"] if print_first else []
                    return run(editor, *argv, *prefix, "--build-resolution-cache", "--output", dest, source, check=False)
                p = command(False)
                assert not p.stdout
                if label in ("lean", "cpp"):
                    assert (p.returncode == 0) == (label == "cpp" or kind == "original")
                state = {"status": p.returncode, "error": p.stderr.decode().strip()}
                if p.returncode:
                    assert dest.read_bytes() == b"untouched"
                else:
                    state.update(observe_cache(dest))
                prior = dest.read_bytes()
                printed = command(True)
                assert printed.returncode == p.returncode and dest.read_bytes() == prior and p.stderr == printed.stderr
                if not printed.returncode:
                    assert printed.stdout == initialpath
                state["printed"] = printed.stdout.decode().strip()
                result["commands"][label] = state
            records[family][kind] = result
    return records


def x86(w, tool):
    w.mkdir(exist_ok=True)
    init = runpy.run_path(str(PACKAGE / "resident-7913/package.py"))
    api = runpy.run_path(str(PACKAGE / "strip-packages/active-pht/replay.py"))
    guest = w / "observer.so"
    run(api["clang"], "--target=x86_64-linux-gnu", "-nostdlib", "-shared", "-fPIC", "-isystem", api["includes"],
        "-fuse-ld=" + api["ld"], PACKAGE / "strip-packages/active-pht/guest.c", "-o", guest)
    exe = init["BOOT"]
    path = init["rpath"](tool, exe)
    before, after = w / "stripped-x86-patchelf", w / "edited-x86-patchelf"
    run(tool, "--page-size", "8192", "--set-rpath", init["pad"](path,800), "--output", before, exe)
    run(init["Q"], init["STRIP"], before)
    run(tool, "--set-rpath", init["pad"](path,1600), "--output", after, before)
    result = {}
    for label, file in (("stripped", before), ("second_edit", after)):
        p = run(init["Q"], "-E", "PACKAGE_EXE=" + str(file), "-E", "LD_PRELOAD=" + str(guest), file, "--version")
        assert p.stdout == b"patchelf 0.19.2\n"
        hits = [s for s in p.stderr.decode().splitlines() if s.startswith("observed main")]
        assert len(hits) == 1
        result[label] = dict(sha256=sha(file.read_bytes()), observation=hits[0])
    assert "file=0x4a000 va=0x45e000 rows=14 PT_PHDR=1" in result["stripped"]["observation"]
    libc = init["rpath"](tool, init["XZ"]).split(":")[-1]
    trial = init["xz_work"](w / "xz", [[init["Q"], after]], libc, 8192, 1600)
    result["xz"] = {k: trial[k] for k in ("compressed_sha256","origin_provider","withdrawn_status")}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selected", type=Path, default=ROOT / "editor/.lake/build/bin/patchelf")
    parser.add_argument("--candidate", type=Path)
    args = parser.parse_args()
    tool = args.selected.resolve()
    candidate = args.candidate.resolve() if args.candidate else None
    assert sha(tool.read_bytes()) == SELECTED
    with tempfile.TemporaryDirectory(prefix="patchelf-active-consumer-") as tmp:
        w = Path(tmp)
        for f in ("patchelf.cc", "patchelf.h", "elf.h"):
            (w / f).write_bytes(run("git", "-C", ROOT, "show", UPSTREAM + ":src/" + f).stdout)
        cpp = w / "upstream"
        run("c++", "-std=c++17", "-O1", w / "patchelf.cc", "-o", cpp)
        receipt = {"upstream": UPSTREAM, "selected_native_sha256": SELECTED,
                   "native_libc": os.confstr("CS_GNU_LIBC_VERSION"), "native_page": os.sysconf("SC_PAGE_SIZE"),
                   "png": png(w, tool, cpp, candidate), "x86": x86(w, tool)}
        if candidate:
            receipt["candidate_sha256"] = sha(candidate.read_bytes())
            receipt["x86_candidate"] = x86(w / "candidate", candidate)
        print(json.dumps(receipt, sort_keys=True, indent=2))


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--dso":
        print(json.dumps(dso(Path(sys.argv[2]))))
    else:
        main()
