"""Predict both public outputs from one original and run the original and changed consumer."""
import argparse
import hashlib
import json
import os
import runpy
from pathlib import Path
import struct
import subprocess
import tempfile

REPO = Path(__file__).resolve().parents[4]
GUEST = r"""
#include <link.h>
#include <stdio.h>
extern int value(void);
int lib(void) {return 1;}
int main(void) {
    int debug = -1;
    for (const ElfW(Dyn) *row = _DYNAMIC; row->d_tag; ++row)
        if (row->d_tag == DT_DEBUG) debug = row->d_un.d_ptr != 0;
    printf("%ld %d %d\n", (long)_DYNAMIC[0].d_tag, debug, value());
    return 0;
}
"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def directory(src):
    assert src[:6] == b"\x7fELF\x02\x01"
    start, = struct.unpack_from("<Q", src, 40)
    width, count, names = struct.unpack_from("<HHH", src, 58)
    rows = [struct.unpack_from("<II4QIIQQ", src, start + i * width) for i in range(count)]
    strings = rows[names][4]
    return {src[strings + row[0]:].split(b"\0", 1)[0]: (strings + row[0], row) for row in rows}


def no_interpreter(call, work, native):
    # Reuse the maintained native entry point. This program reads its own compiled table.
    entry = runpy.run_path(str(REPO / "editor/tests/debug_permissions.py"))["GUEST"].split("#ifdef FIXED")[0]
    guest = entry + """
extern const volatile Elf64_Dyn _DYNAMIC[] __attribute__((visibility("hidden")));
int probe(unsigned long *sp) {
    for (const volatile Elf64_Dyn *d = _DYNAMIC; d->d_tag; ++d)
        if (d->d_tag == DT_DEBUG) return 41;
    return 40;
}
"""
    (work / "static.c").write_text(guest)
    call(["cc", "-nostdlib", "-fPIE", "-fno-stack-protector", "-fuse-ld=bfd", "-pie",
          "-Wl,--no-dynamic-linker,-z,norelro,--spare-dynamic-tags=6", "static.c", "-o", "static"]).check_returncode()
    app = work / "static"
    data = bytearray(app.read_bytes())
    base, size = directory(bytes(data))[b".dynamic"][1][4:6]
    rows = list(struct.iter_unpack("<QQ", data[base:base + size]))
    stop = next(i for i, r in enumerate(rows) if r[0] == 0)
    keep = [r for r in rows[:stop] if r[0] not in {4, 6, 10, 11, 21, 0x6ffffef5}]
    assert any(t == 5 for t, _ in keep)
    for i, pair in enumerate(keep + [(0, 0)]):
        struct.pack_into("<QQ", data, base + 16*i, *pair)
    app.write_bytes(data)
    assert call(["./static"]).returncode == 40
    extent = base + 16*(len(keep) + 1)
    predicted = data[:base] + struct.pack("<QQ", 21, 0) + data[base:extent] + data[extent+16:]
    out = work / "out"
    call([native, "--add-debug-tag", "--output", out, app]).check_returncode()
    assert out.read_bytes() == predicted and call(["./out"]).returncode == 41
    refused = call([native, "--set-rpath", "lib", "--output", out, app])
    assert refused.returncode == 1 and "requires one DT_STRSZ" in refused.stderr and out.read_bytes() == predicted
    return {"original_sha256":sha(data), "debug_sha256":sha(predicted),
            "original_guest":40, "debug_guest":41, "set_stderr":refused.stderr.strip()}


def run(native, observe=None):
    env = dict(os.environ, LC_ALL="C")
    env.pop("LD_LIBRARY_PATH", None)
    env.pop("LD_PRELOAD", None)
    env.pop("LD_AUDIT", None)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "lib").mkdir()
        (work / "lib.c").write_text("int value(void) {return 73;}\n")
        (work / "main.c").write_text(GUEST)

        def call(args, *, private=False):
            return subprocess.run(args, cwd=work, env=env | ({"LD_LIBRARY_PATH": "lib"} if private else {}),
                                  capture_output=True, text=True, check=False)

        for args in [
            ["cc", "-fuse-ld=bfd", "-fPIC", "-shared", "lib.c", "-Wl,-soname,libguest.so", "-o", "lib/libguest.so"],
            ["cc", "-fuse-ld=bfd", "-no-pie", "-rdynamic", "-Wl,--spare-dynamic-tags=4", "main.c", "-Llib", "-lguest", "-o", "app"],
        ]:
            call(args).check_returncode()
        src = (work / "app").read_bytes()
        sections = directory(src)
        base, size = sections[b".dynamic"][1][4:6]
        name_pos, strtab = sections[b".dynstr"]
        pool_start, pool_size = strtab[4:6]
        index = src[pool_start:pool_start + pool_size].index(b"lib\0")
        rows = list(struct.iter_unpack("<QQ", src[base:base + size]))
        stop = next(i for i, (tag, _) in enumerate(rows) if tag == 0)
        original_debug, = [i for i, (tag, _) in enumerate(rows[:stop]) if tag == 21]
        assert stop + 1 < len(rows) and all(tag not in (15, 29) for tag, _ in rows[:stop])
        orig = bytearray(src)
        struct.pack_into("<QQ", orig, base + 16 * original_debug, 24, 0)  # DT_BIND_NOW
        results = []
        for named in [True, False]:
            before = orig.copy()
            if not named:
                before[name_pos + len(b".dynstr") - 1] = ord("X")
            (work / "app").write_bytes(before)
            if observe is not None:
                observe(work / "app", named)
            exp = f"{rows[0][0]} -1 73"
            original = call(["./app"], private=True)
            assert (original.returncode, original.stdout.strip()) == (0, exp), original
            missing = call(["./app"])
            assert missing.returncode and "libguest.so" in missing.stderr, missing
            for what, args, tag, operand in [
                ("DEBUG", ["--add-debug-tag"], 21, 0), ("SET", ["--set-rpath", "lib"], 29, index),
            ]:
                predicted = (before[:base] + struct.pack("<QQ", tag, operand) +
                             before[base:base + 16 * (stop + 1)] + before[base + 16 * (stop + 2):])
                out = work / "out"
                out.write_bytes(b"sentinel")
                out.chmod(0o755)
                edit = call([native, *args, "--output", "out", "app"])
                row = {"dynstr_named": named, "request": what, "original_sha256": sha(before),
                       "original_guest": original.stdout.strip(), "exit": edit.returncode}
                if what == "SET" and not named:
                    assert edit.returncode and "cannot find section '.dynstr'" in edit.stderr and out.read_bytes() == b"sentinel", edit
                    row["stderr"] = edit.stderr.strip()
                else:
                    edit.check_returncode()
                    assert out.read_bytes() == predicted
                    guest = call(["./out"], private=(what == "DEBUG"))
                    assert (guest.returncode, guest.stdout.strip()) == (0, f"{tag} {1 if what == 'DEBUG' else -1} 73"), guest
                    row.update(output_sha256=sha(predicted), guest=guest.stdout.strip())
                results.append(row)
        return {"native_sha256":sha(native.read_bytes()), "compiler":call(["cc","--version"]).stdout.splitlines()[0],
                "machine":os.uname().machine, "str_index":index, "dynamic_offset":base, "live_count":stop,
                "original_debug_ordinal":original_debug, "results":results,
                "no_interpreter":no_interpreter(call, work, native)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=REPO / "editor/.lake/build/bin/patchelf")
    print(json.dumps(run(parser.parse_args().native.resolve()), indent=2))
