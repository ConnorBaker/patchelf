"""Run current x86-64 commands and their package consumers under the released Ubuntu loader."""

import gzip
import hashlib
import json
import os
import shlex
import shutil
import struct
import subprocess as sp
import sys
from pathlib import Path

build, work, qemu = map(Path, sys.argv[1:])
work.mkdir()
sys.path.insert(0, str(build / "product/editor/tests"))
import comparison
import debug_move
import rename

sysroot = build / "sysroot"
guest = build / "libc"
prefix = [qemu, "-L", guest]
tools = {"lean": build / "editor.x86", "cpp": build / "cpp.x86"}
env = {
    k: v
    for k, v in os.environ.items()
    if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "PATCHELF_DEBUG")
}
env["LC_ALL"] = "C"
host = dict(
    env,
    LD_LIBRARY_PATH=str(sysroot / "usr/lib/aarch64-linux-gnu"),
    PATH=str(sysroot / "usr/bin") + ":" + env["PATH"],
)


def run(*cmd, expect=0, **kw):
    p = sp.run(cmd, capture_output=True, env=kw.pop("env", env), timeout=40, **kw)
    assert expect is None or p.returncode == expect, (cmd, p.returncode, p.stdout[:120], p.stderr[:350])
    return p


def gcc(*args, **kw):
    return run(
        sysroot / "usr/bin/x86_64-linux-gnu-gcc-13", "--sysroot=" + str(sysroot), *args, env=host, **kw
    )


def target(*args, **kw):
    return run(*prefix, *args, **kw)


def bfd(tool, *args, **kw):
    return run(sysroot / ("usr/bin/x86_64-linux-gnu-" + tool), *args, env=host, **kw)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def stamp(p):
    b = p.read_bytes()
    return {"sha256": sha(b), "bytes": len(b)}


j = {"programs": {k: stamp(v) for k, v in tools.items()}, "gzip": {}, "rename": {}, "stock": {}}
# Supply the same long search path as the established 703 gzip experiment via the file interface.
source = build / "gzip/usr/bin/gzip"
libc = guest / "usr/lib/x86_64-linux-gnu/libc.so.6"
loader = guest / "usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2"
terms = ["$ORIGIN/lib"]
while len(":".join(terms)) < 8192:
    terms.append(f"$ORIGIN/../plugins/plugin-{len(terms) - 1:04d}/lib")
wanted = ":".join(terms).encode()
assert len(wanted) == 8201
response = work / os.fsdecode(b"file-\xff")
response.write_bytes(wanted)
payload = b"common package data\n" * 8192
for label, editor in tools.items():
    folder = work / ("gzip-" + label)
    folder.mkdir()
    (folder / "lib").mkdir()
    link = folder / "lib/libc.so.6"
    link.symlink_to(libc)
    result = {"source": stamp(source), "artifacts": {}}
    for kind, operand in [("regular", b"@" + os.fsencode(response)), ("pipe", "@/dev/stdin")]:
        out = folder / kind
        red = target(
            editor,
            "--print-rpath",
            "--set-rpath",
            operand,
            "--output",
            out,
            source,
            input=wanted if kind == "pipe" else None,
        )
        assert red.stdout == b"\n" and not red.stderr
        assert target(editor, "--print-rpath", out).stdout == (wanted if kind == "regular" else b"") + b"\n"
    out = folder / "regular"
    bfd("strip", "-o", folder / "stripped", out)
    bfd("objcopy", out, folder / "copied")
    for mode in ("private", "withdrawn"):
        if mode == "withdrawn":
            link.unlink()
        for kind in ("regular", "stripped", "copied", "pipe"):
            f = folder / kind
            meta = result["artifacts"].setdefault(kind, stamp(f))
            listed = target(loader, "--list", f).stdout
            private = os.fsencode(link) in listed
            assert private == (mode == "private" and kind != "pipe"), (kind, mode, listed)
            stream = target(f, "-n", "-c", input=payload).stdout
            assert (
                gzip.decompress(stream) == payload
                and target(editor, "--print-rpath", f).stdout == (b"" if kind == "pipe" else wanted) + b"\n"
            )
            meta[mode] = {"uses_bundle": private, "gzip_bytes": len(stream), "gzip_sha256": sha(stream)}
    j["gzip"][label] = result
fixture = work / "symbols"
fixture.mkdir()
mapping = fixture / "map"
mapping.write_text("vapi fresh_package_name\nV2 renamed_version_label\n")
probe = fixture / "lookup"
gcc("-Wall", "-Werror", build / "product/editor/tests/rename_lookup.c", "-ldl", "-o", probe)


def library(out, body, *flags):
    gcc(
        "-shared",
        "-fPIC",
        "-nostdlib",
        "-Wl,--build-id=none,-z,relro,--spare-dynamic-tags=0",
        "-x",
        "c",
        "-",
        "-x",
        "none",
        *flags,
        "-o",
        out,
        input=body.encode(),
    )


original = fixture / "base.so"
rename.fixture(original, "gnu", library)
name_list = lambda f: rename.symbol_names(f, comparison.sections)
src = original.read_bytes()
orig_names = name_list(original)
ordinal = str(orig_names.index("vapi"))
_, _, rows = comparison.sections(src)
(dyn,) = [s for s in rows if s[1] == 6]
pool = rows[dyn[6]]


def observe(p, name, absent):
    return target(probe, p, name, ordinal, absent).stdout.decode().split()


assert observe(original, "vapi", "fresh_package_name") == ["22", "11", "22", "22", "vapi"]
memory_probe = fixture / "debug-and-protection"
c = debug_move.OBSERVER.replace('dlsym(h,"call")', "dlsym(h,argv[3])").replace("call()!=73", "call()!=22")
gcc("-x", "c", "-", "-ldl", "-o", memory_probe, input=c.encode())


def memory(path, name):
    b = path.read_bytes()
    (ph,) = struct.unpack_from("<Q", b, 32)
    stride, n = struct.unpack_from("<HH", b, 54)
    ds = next(r for i in range(n) if (r := struct.unpack_from("<II6Q", b, ph + i * stride))[0] == 2)
    word = next(v for t, v in struct.iter_unpack("<QQ", b[ds[2] : ds[2] + ds[5]]) if t == 5)
    return target(memory_probe, path, str(word), name).stdout.decode().split()


assert memory(original, "vapi") == ["-1", "0", "1"]


def dynamic(path):
    b = path.read_bytes()
    (ph,) = struct.unpack_from("<Q", b, 32)
    stride, n = struct.unpack_from("<HH", b, 54)
    ds = next(row for i in range(n) if (row := struct.unpack_from("<II6Q", b, ph + i * stride))[0] == 2)
    ys = list(struct.iter_unpack("<QQ", b[ds[2] : ds[2] + ds[5]]))
    tags = [t for t, _ in ys]
    return ds[2], tags[: tags.index(0)], len(ys)


old_off, tags, n = dynamic(original)
assert 21 not in tags and len(tags) + 1 == n
for label, editor in tools.items():
    result = {"source": stamp(original), "source_dynamic_offset": old_off}
    for keep in (False, True):
        flag = ["--no-clobber-old-sections"] if keep else []
        output = fixture / (label + str(keep) + ".so")
        act = target(
            editor,
            *flag,
            "--print-needed",
            "--print-rpath",
            "--add-debug-tag",
            "--rename-dynamic-symbols",
            mapping,
            "--output",
            output,
            original,
        )
        assert act.stdout == target(editor, "--print-needed", "--print-rpath", original).stdout
        final = output.read_bytes()
        off, newtags, _ = dynamic(output)
        assert newtags.count(21) == 1 and off != old_off
        look = observe(output, "fresh_package_name", "vapi")
        assert look[:4] == ["22", "11", "22", "22"]
        expected = sorted(
            {"vapi": "fresh_package_name", "V2": "renamed_version_label"}.get(s, s) for s in orig_names
        )
        assert sorted(name_list(output)) == expected
        fixed = [final[s[4] : s[4] + s[5]] == src[s[4] : s[4] + s[5]] for s in (dyn, pool)]
        if keep:
            assert fixed == [True, True], (label, fixed)
        runtime = memory(output, "fresh_package_name")
        assert runtime == ["0", "0" if label == "lean" else "1", "1"]
        result["flagged" if keep else "plain"] = {
            **stamp(output),
            "dynamic_offset": off,
            "original_dynamic_and_pool": fixed,
            "lookup": look,
            "runtime_debug_writepermission_strtab": runtime,
            "stdout": act.stdout.decode(),
        }
    j["rename"][label] = result
# The original upstream script invokes just its relative patchelf. Use a launcher to enter x86 user mode.
src = build / "cpp/tests"
stock_base = work / "stock"
stock_base.mkdir()
so = stock_base / "libshared-rpath.so"
gcc(
    "-g",
    "-O2",
    "-fpic",
    "-Wl,--disable-new-dtags",
    "-shared",
    "-L.",
    "-Wl,-rpath=a_symbol_name",
    src / "shared-rpath.c",
    "-o",
    so,
)
for label, editor in {**tools, "prior6e": build / "6e2c9c9f8.native"}.items():
    one = stock_base / label
    tests = one / "tests"
    tests.mkdir(parents=True)
    bin = one / "src"
    bin.mkdir()
    shutil.copy2(src / "shared-rpath.sh", tests / "shared-rpath.sh")
    shutil.copy2(so, tests / so.name)
    wrapper = bin / "patchelf"
    wrapper.write_text(
        "#!/bin/sh\nunset LD_LIBRARY_PATH\nexec " + shlex.join(list(map(str, [*prefix, editor]))) + ' "$@"\n'
    )
    wrapper.chmod(0o755)
    environ = dict(
        host,
        NM=str(sysroot / "usr/bin/x86_64-linux-gnu-nm"),
        STRINGS=str(sysroot / "usr/bin/x86_64-linux-gnu-strings"),
    )
    p = run("/bin/sh", "./shared-rpath.sh", cwd=tests, expect=None, env=environ)
    artifacts = {}
    for f in sorted((tests / "scratch/shared-rpath").glob("*.so")):
        strings = bfd("strings", f).stdout.splitlines()
        artifacts[f.name] = {
            **stamp(f),
            "old_names": sum(b"a_symbol_name" in s for s in strings),
            "x_markers": sum(b"XXXXXXXX" in s for s in strings),
            "foo_call": target(probe, f, "foo").stdout.decode().strip(),
        }
    j["stock"][label] = {
        "status": p.returncode,
        "stdout": p.stdout.decode(),
        "stderr": p.stderr.decode(),
        "script": stamp(tests / "shared-rpath.sh"),
        "input": stamp(so),
        "artifacts": artifacts,
    }
early = build / "893699da6.native"
before = fixture / "prior-file"
before.write_bytes(b"sentinel")
refused = target(
    early,
    "--no-clobber-old-sections",
    "--print-rpath",
    "--print-needed",
    "--add-debug-tag",
    "--rename-dynamic-symbols",
    mapping,
    "--output",
    before,
    original,
    expect=1,
)
assert before.read_bytes() == b"sentinel" and refused.stdout == b"\n"
old_gzip = fixture / "prior-gzip"
target(early, "--set-rpath", "@/dev/stdin", "--output", old_gzip, source, input=wanted)
assert target(early, "--print-rpath", old_gzip).stdout == wanted + b"\n"
j["predecessor"] = {
    "first_debug_flagged_rename": {
        "status": refused.returncode,
        "stdout": refused.stdout.decode(),
        "stderr": refused.stderr.decode(),
        "unchanged_destination": True,
    },
    "pipe_selected_regular_path": True,
    "pipe_gzip": stamp(old_gzip),
    "editor": stamp(early),
    "historical_editor": stamp(build / "6e2c9c9f8.native"),
}
assert j["stock"]["lean"]["status"] == j["stock"]["cpp"]["status"] == 0
print(json.dumps(j, indent=2))
