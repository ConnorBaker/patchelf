"""AArch64 GNU ELF replay. Pass the pinned C++ and selected Lean patchelf executables."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

ARCHIVE = Path(__file__).resolve().parents[1] / "compact-editor/resolution-note"
fixture = runpy.run_path(str(ARCHIVE / "first-build/property-carrier/check.py"))
rows = fixture["rows"]
sections = fixture["STRUCTURE"]["cache"].sections
CACHE = ".note.nixos.ldcache"
BUILD_ID = ".note.gnu.build-id"
PROGRAM = """extern const char *zlibVersion(void);
const char *package_version(void) { return zlibVersion(); }
int package_status(void) { return zlibVersion()[0]; }
char declared_byte = 42;
"""


def run(*args):
    env = {k: v for k, v in os.environ.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT")}
    return subprocess.run(args, env=env, capture_output=True, check=True).stdout


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def named(so, name):
    dest = so.parent / "dump"
    dest.unlink(missing_ok=True)
    # A separate output keeps even the unedited source byte-for-byte original.
    run("objcopy", "--dump-section", name + "=" + str(dest), so, so.parent / "objcopy-output")
    return dest.read_bytes() if dest.exists() else None


def observe(so, lib, provider):
    assert run(so.parent / "call", so).split() == [provider, os.fsencode(lib)]
    assert run(so.parent / "call", so, "declared").strip() == b"42"
    lines = run(so.parent / "observe", so).splitlines()
    assert int(lines[-1].split()[1]) == provider[0]
    records = {}
    for line in lines:
        if not line.startswith(b"segment 4 "):
            continue
        _, _, va, hexdata = line.split(b" ", 3)
        data = bytes.fromhex(hexdata.decode())
        offset = 0
        while offset < len(data):
            n, length, kind = struct.unpack_from("<III", data, offset)
            desc = offset + 12 + (n + 3) // 4 * 4
            stop = desc + (length + 3) // 4 * 4
            assert stop <= len(data)
            owner = data[offset+12:offset+12+n]
            records.setdefault((owner, kind), []).append(
                (int(va, 16) + offset, data[desc:desc+length], data[offset:stop]))
            offset = stop
    build_id = named(so, BUILD_ID)
    [(_, ident, packet)] = records[(b"GNU\0", 3)]
    assert packet == build_id
    return named(so, CACHE), records.get((b"NixOS\0", 0x63a86cb6), []), ident


def check(tool, src, lib, provider, ident, tail, contribution_env):
    before = src.read_bytes()
    out = src.parent / "edited.so"
    run(tool, "--build-resolution-cache", "--output", out, src)
    raw = out.read_bytes()
    cache, live, new_id = observe(out, lib, provider)
    expected = b"libz.so.1\0=" + os.fsencode(lib) + b"\0\0"
    [(va, desc, packet)] = live
    assert cache == packet and desc == expected and new_id == ident
    need = len(cache) + len(named(src, BUILD_ID))
    assert before[tail:tail+need] == bytes(need) and tail // 4096 == (tail+need-1) // 4096
    assert all(s[1] == 8 or not s[5] or s[4]+s[5] <= tail or s[4] >= tail+need for s in sections(before)[2])

    # Replace only the named reading with a different, still well-formed record.
    sh, stride, ss = sections(raw)
    s = dict(fixture["sections"](raw))[CACHE.encode()]
    i = ss.index(s)
    changed = bytearray(cache)
    changed[cache.index(expected)] ^= 1
    alternate = bytearray(raw)
    struct.pack_into("<Q", alternate, sh+i*stride+24, len(raw))
    alternate.extend(changed)
    control = src.parent / "control.so"
    control.write_bytes(alternate)
    assert observe(control, lib, provider) == (changed, live, ident)

    if contribution_env is not None:
        split = src.parent / "split.so"
        alternate = bytearray(raw)
        alternate.extend(bytes(-len(raw) % s[8]))
        struct.pack_into("<Q", alternate, sh+i*stride+24, len(alternate))
        alternate.extend(cache)
        split.write_bytes(alternate)
        assert observe(split, lib, provider) == (cache, live, ident)
        detached = src.parent / "detached.so"
        struct.pack_into("<QQ", alternate, sh+i*stride+8, s[2] & ~2, 0)
        detached.write_bytes(alternate)
        assert observe(detached, lib, provider) == (cache, live, ident)
        run(tool, "--build-resolution-cache", detached)
        assert detached.read_bytes() == alternate
        directory = dict(fixture["sections"](raw))
        foreign = bytearray(raw)
        note = directory[BUILD_ID.encode()]
        foreign[note[4]+note[5]-1] ^= 1
        (src.parent / "foreign.so").write_bytes(foreign)
        obj = src.parent / "object.so"
        address, = [int(line.split()[0],16) for line in run("nm","-D","--defined-only",out).splitlines()
                    if line.split()[-1] == b"declared_byte"]
        cell, = [p[2]+address-p[3] for _,p in rows(raw) if p[0] == 1 and p[3] <= address < p[3]+p[5]]
        assert raw[cell] == 42
        altered = bytearray(raw)
        altered[cell] = 43
        obj.write_bytes(altered)
        assert run(src.parent / "call", obj, "declared").strip() == b"43"
        (src.parent / "requested.bin").write_bytes(expected)
        origin = runpy.run_path(str(Path(__file__).with_name("record-origin.py")))
        origin["exercise"](out, rows, sh+i*stride, cache, provider, contribution_env)
        subprocess.run(["lean", "-DwarningAsError=true", Path(__file__).with_name("CacheContribution.lean").resolve()],
                       env=contribution_env, check=True)

    # Withdraw the last packet from its active PT_NOTE, keeping its section and GNU build ID.
    [(at, p)] = [(at, p) for at, p in rows(raw) if p[0] == 4 and p[3] <= va < p[3]+p[5]]
    keep = va - p[3]
    assert keep+len(packet) == p[5]
    alternate = bytearray(raw)
    struct.pack_into("<QQ", alternate, at+32, keep, keep)
    control.write_bytes(alternate)
    assert observe(control, lib, provider) == (cache, [], ident)
    assert src.read_bytes() == before and out.read_bytes() == raw
    return {"native_sha256": sha(tool.read_bytes()), "output_sha256": sha(raw),
            "headers": len(rows(raw)), "named_offset": s[4], "runtime_va": va,
            "descriptor_bytes": len(desc), "packet_bytes": len(packet), "packet_sha256": sha(packet)}


def compare(d, upstream, theory, lib, contribution=False):
    env = None
    if contribution:
        here = Path(__file__).resolve().parent
        project = here.parents[1] / "theory"
        libpath = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,text=True).strip()
        env = dict(os.environ, LEAN_PATH=str(d)+os.pathsep+libpath, ELF_CONTRIBUTION=str(d))
        subprocess.run(["lean","--root="+str(here),"-o",d/"CachedPath.olean",here/"CachedPath.lean"],env=env,check=True)
    for source, exe in [(ARCHIVE / "first-build/property-carrier/call.c", "call"),
                        (ARCHIVE / "section-owners/observe.c", "observe")]:
        run("cc", source, "-ldl", "-o", d / exe)
    (d / "package.c").write_text(PROGRAM)
    src = d / "original.so"
    run("cc", "-fuse-ld=bfd", "-nostdlib", "-fPIC", "-shared",
        "-Wl,--build-id=sha1,--hash-style=both,-rpath," + str(lib.parent),
        d / "package.c", lib, "-o", src)
    provider, actual = run(d / "call", src).split()
    assert actual == os.fsencode(lib)
    cache, live, ident = observe(src, lib, provider)
    assert cache is None and not live
    load = next(p for _, p in rows(src.read_bytes()) if p[0] == 1 and p[1] & 4)
    assert load[5] == load[6]
    tail = load[2] + load[5]
    return {"input_sha256": sha(src.read_bytes()), "original_headers": len(rows(src.read_bytes())),
            "provider": os.fsdecode(actual), "version": provider.decode(), "build_id": ident.hex(), "tail": tail,
            "upstream": check(upstream, src, lib, provider, ident, tail, env),
            "theory": check(theory, src, lib, provider, ident, tail, env)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    cli.add_argument("theory", type=Path)
    cli.add_argument("--zlib", type=Path, default=fixture["NIX"] / "libz.so.1")
    cli.add_argument("--contribution", action="store_true", help="also check the count-independent Lean note relation")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="elf-build-package-") as tmp:
        result = compare(Path(tmp), args.upstream.resolve(), args.theory.resolve(), args.zlib.absolute(), args.contribution)
        print(json.dumps(result, indent=2))
