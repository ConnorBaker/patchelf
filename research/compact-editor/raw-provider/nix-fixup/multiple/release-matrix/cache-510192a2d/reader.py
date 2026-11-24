"""Replay installed Ubuntu libpng and Nix zlib against three editors in isolated copies."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p/"editor/tests/resolution_note.py").is_file())
notes = runpy.run_path(str(root/"editor/tests/resolution_note.py"))["NOTES"]
directory = runpy.run_path(str(root/"research/compact-editor/resolution-note/structure/replay.py"))["directory"]
previous, candidate, upstream, receipt = (Path(s).resolve() for s in sys.argv[1:])
tools = {"previous": previous, "candidate": candidate, "upstream": upstream}
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
system = Path("/usr/lib/aarch64-linux-gnu")
nix = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib")
png = system/"libpng16.so.16"
zname = "libz.so.1"
before = "$ORIGIN/private:" + str(system)
names = ["ld-linux-aarch64.so.1", "libc.so.6", "libm.so.6", zname]
keep, build = "--no-clobber-old-sections", "--build-resolution-cache"
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
env["LC_ALL"] = "C"
stamp = 1_000_000_000
data = {"editors": {k:digest(v) for k,v in tools.items()},
        "installed": {str(p):digest(p) for p in (png,system/zname,nix/zname)}, "runs": {}}
assert list(data["editors"].values()) == [
    "bd138918868a2fb65d392b8d961834d8ec33048dfd08a23e223560033b8f2036",
    "a85206f2362ec7f4fadce0c9ae30b0768ac98a609a326b88c86bb70fa2005cb0",
    "fa88d69bd65b2632503a622926e51a295cf00ebd07ba58203d6730e6b25600eb"]
assert list(data["installed"].values()) == [
    "cb6e50ae78b927c643263e7c0ae55f846d2a01986d870d2c27e7b999347058ed",
    "52a1d5c0cbffb3596c7f0636cb1af8e131e00eb77ff92d1353057d5161d420d3",
    "1455e102720bad94e13e096bf62c2cfbe988dbeb77c9da89fb7d20c1693667d5"]


def run(argv, check=True, **extra):
    return subprocess.run(argv, env=env | extra, check=check, capture_output=True, text=True)


def named(file):
    raw = file.read_bytes()
    row = directory(raw)[2].get(b".note.nixos.ldcache")
    if row is None:
        return None
    pos, size = row[2][4:6]
    owner, length, kind = struct.unpack_from("<III", raw, pos)
    assert (owner, kind, raw[pos+12:pos+18]) == (6, 0x63a86cb6, b"NixOS\0")
    assert size == 20 + length + (-length % 4)
    return raw[pos+20:pos+20+length]


def descriptor(entries):
    return b"".join((name + "\0" + value + "\0").encode() for name,value in entries) + b"\0"


def retained(src, out):
    a, b = src.read_bytes(), out.read_bytes()
    windows = [(name, s[4], s[4]+s[5]) for name, (_, _, s) in directory(a)[2].items()
               if s[1] not in (0,8) and s[5]]
    return {"nonempty_file_sections": len(windows),
            "changed_original_ranges": [n.decode() for n,lo,hi in windows if a[lo:hi] != b[lo:hi]]}

with TemporaryDirectory(prefix="patchelf-png-cache-") as tmp:
    work = Path(tmp)
    (work/"notes.h").write_text(notes)
    reader = work/"reader"
    run(["cc", "-O2", "-I", work, here/"png-reader.c", "-ldl", "-o", reader])
    pixel = work/"pixel.png"
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                  "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    orig_png, orig_z = work/"ubuntu-png", work/"nix-zlib"
    shutil.copyfile(png, orig_png)
    shutil.copyfile(nix/zname, orig_z)

    def read(file, expected, provider, as_png):
        args = [reader,file,pixel] if as_png else [reader,file]
        result = run(args, LD_DEBUG="bindings")
        actual = named(file)
        rows = result.stdout.splitlines()
        live = [bytes.fromhex(row[6:]) for row in rows if row.startswith("cache ")]
        assert actual == expected and live == ([] if actual is None else [actual]), (file, actual, expected, live)
        lib = Path(next(row[9:] for row in rows if row.startswith("provider ")))
        assert lib.samefile(provider)
        version = next(row[5:] for row in rows if row.startswith("zlib "))
        record = {"elf_sha256": digest(file), "descriptor_hex": actual.hex() if actual else None,
                  "mapped_notes": len(live), "zlib_version": version,
                  "provider": str(lib).replace(str(work), "$WORK"), "provider_sha256": digest(lib)}
        if as_png:
            assert "pixel 112233ff" in rows
            hits = re.findall(r"binding file " + re.escape(str(file)) +
                              r" \[0\] to (.+?) \[0\]: normal symbol `inflate'", result.stderr)
            assert len(hits) == 1 and Path(hits[0]).samefile(provider), hits
            record.update(pixel="112233ff", inflate_bound_to=record["provider"])
        return record

    initial = descriptor((n, "?$ORIGIN/private:=" + str(system/n)) for n in names)
    rebuilt = descriptor([(zname, "=" + str(nix/zname))])
    libc = Path(run([upstream, "--print-rpath", orig_z]).stdout.strip())
    zdesc = descriptor((n, "=" + str(libc/n)) for n in ("ld-linux-aarch64.so.1", "libc.so.6"))
    data["pristine"] = {"png": read(orig_png, None, system/zname, True),
                        "zlib": read(orig_z, None, orig_z, False)}
    prepared = work/"prepared.so"
    run([upstream, "--set-rpath", before, "--output", prepared, orig_png])
    private = work/"private"/zname
    private.parent.mkdir()
    shutil.copyfile(nix/zname, private)
    data["prepared_png"] = read(prepared, None, private, True)
    for label, tool in tools.items():
        cases = data["runs"][label] = {}
        for kind, src, desc in (("png", prepared, initial), ("zlib", orig_z, zdesc)):
            out = work/(label+"-"+kind+".so")
            out.write_bytes(b"keep destination\n")
            os.utime(out, ns=(stamp, stamp))
            p = run([tool, keep, build, "--output", out, src], check=False)
            assert not p.stdout
            first = cases[kind] = {"status": p.returncode, "stderr": p.stderr, "after_flagged": digest(out)}
            if label == "previous":
                assert p.returncode == 1 and out.read_bytes() == b"keep destination\n" and out.stat().st_mtime_ns == stamp
                run([tool, build, "--output", out, src])
                first["first_publication"] = "unflagged"
            else:
                assert p.returncode == 0 and not p.stderr
                first["first_publication"] = "flagged"
            first["first"] = read(out, desc, private if kind == "png" else out, kind == "png")
            first["fixed_ranges"] = retained(src, out)
            if label == "candidate":
                assert not first["fixed_ranges"]["changed_original_ranges"]
            os.utime(out, ns=(stamp, stamp))
            run([tool, keep, build, out])
            assert out.stat().st_mtime_ns == stamp and digest(out) == first["first"]["elf_sha256"]
            first["repeat_mtime_ns"] = out.stat().st_mtime_ns
            if kind == "png":
                private.rename(work/"withdrawn")
                first["withdrawn"] = read(out, initial, system/zname, True)
                (work/"withdrawn").rename(private)
                cleared = work/(label+"-cleared.so")
                run([tool, "--set-rpath", str(nix), "--output", cleared, out])
                first["cleared"] = read(cleared, None, nix/zname, True)
                assert initial not in cleared.read_bytes()
                first["old_descriptor_absent_from_bytes"] = True
                dst = work/(label+"-rebuilt.so")
                run([tool, *([] if label == "previous" else [keep]), build, "--output", dst, cleared])
                first["rebuilt"] = read(dst, rebuilt, nix/zname, True)
    assert digest(orig_png) == digest(png) and digest(orig_z) == digest(nix/zname)
receipt.write_bytes(gzip.compress((json.dumps(data, indent=2, sort_keys=True) + "\n").encode(), mtime=0))
