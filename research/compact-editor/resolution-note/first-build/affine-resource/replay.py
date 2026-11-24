"""Rebuild the original-placement proof and exercise both ordinary file actions."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repeat = here.parents[1] / "repeat"
manifest = repeat / (sys.argv[2] if len(sys.argv) > 2 else "direct-shared-package.json")
assert manifest.name in {"direct-shared-package.json", "direct-packed-package.json"}
release = json.loads(manifest.read_bytes())
assert subprocess.check_output(["lean", "--version"], text=True).strip() == release["sdk"]
editor = Path(sys.argv[1]).resolve()
normal = editor / ".lake/build"
lib = normal / "lib/lean"
native = normal / "bin/patchelf"
zlib = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1")
hello = Path("/nix/store/hwrycgha80xa6n743pfqa3s1wn4bakx7-hello-2.12.3/bin/hello")
libc = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib")
measure = runpy.run_path(str(repeat / "direct_release.py"))["measurements"]
actual = measure(editor, release["distribution"], manifest)
assert actual["editor_sha256"] == release["editor_sha256"]
assert actual["bindings"] == release["bindings"]
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="source-affine-") as temporary:
    work = Path(temporary)
    env = dict(os.environ, LC_ALL="C", CACHE_CASE=str(work), LEAN_PATH=os.pathsep.join(map(str,
        (work, lib, editor/"proofs/.lake/build/lib/lean", editor / "proofs/.lake/packages/batteries/.lake/build/lib/lean"))))
    def run(*args, ok=True):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True)
        if ok and result.returncode:
            sys.stderr.buffer.write(result.stdout + result.stderr)
            result.check_returncode()
        return result
    def observe(path, *ranges):
        return run(work / "live", path, *ranges).stdout.decode().splitlines()
    def fingerprint(name):
        print(name, digest(work / name), (work / name).stat().st_size)

    root = here.parents[2]
    shared = {"Win": root / "strict-shorter/Win.lean", "Projection": root / "armhf-interpreter-prefix/projected/Projection.lean"}
    mods = ["OriginalPlace", "Backing", "Source", "Win", "Projection", "Windows", "ReadNote", "Metadata", "PackageFirst", "FileFirst"]
    for name in mods:
        shutil.copyfile(shared.get(name, here / (name + ".lean")), work / (name + ".lean"))
        if name == "OriginalPlace" and manifest.name == "direct-packed-package.json":
            run("patch", "--batch", "-p0", "-i", str(here / "packed.patch"))
        checked = run("lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")
        print(checked.stdout.decode().strip(), end="\n" if checked.stdout else "")
    run("leanchecker", "--fresh", "FileFirst")
    proof_lines = sum(len((work / (name+".lean")).read_bytes().splitlines()) for name in mods)
    print("fresh FileFirst kernel passed", proof_lines, "additional proof lines")
    def certify(source, output, expected):
        print(run("lean", "--load-dynlib=" + str(normal / "lib/libelf__editor_Editor.so"), "--run",
                  str(here / "Apply.lean"), str(work/source), str(work/output), expected).stdout.decode(), end="")
    if os.environ.get("CACHE_SHARE_SCHEDULE") == "1":
        trial = work / "shared"
        trial.mkdir()
        subprocess.run([sys.executable, str(here/"schedule.py"), str(editor), str(here)], cwd=trial,
                       env=dict(env, LEAN_PATH=str(trial)+os.pathsep+env["LEAN_PATH"]), check=True)
    run("cc", "-O2", "-o", "live", str(here / "live.c"), "-ldl")
    shutil.copyfile(zlib, work / "source")
    for arg in ("cache", "path-out"):
        options = ["--build-resolution-cache"] if arg == "cache" else ["--set-rpath", "$ORIGIN/" + "lib/" * 1024]
        run(native, *options, "--output", arg, "source")
    (work / "path").write_bytes(options[-1].encode())
    print(run("lean", "--load-dynlib=" + str(normal / "lib/libelf__editor_Editor.so"), str(here / "Probe.lean")).stdout.decode(), end="")
    shutil.copyfile(work / "source", work / "inplace")
    run(native, "--build-resolution-cache", "inplace")
    assert (work/"inplace").read_bytes() == (work/"cache").read_bytes()
    os.utime(work / "inplace", ns=(1000000000,1000000000))
    run(native, "--build-resolution-cache", "inplace")
    assert (work/"inplace").stat().st_mtime_ns == 1000000000
    shutil.copyfile(work / "source", work / "printed")
    old_print = run(native, "--print-rpath", "source").stdout
    assert run(native, "--print-rpath", "--build-resolution-cache", "printed").stdout == old_print
    assert (work/"printed").read_bytes() == (work/"cache").read_bytes()
    certify("source", "cache", "yes")
    payload = (work / "cache").read_bytes()[262592:262592 + 212]
    assert observe(work / "source") == ["headers 6", "1.3.2"]
    assert observe(work / "cache") == ["headers 8", "segment 4 401c0 " + payload.hex(), "1.3.2"]
    assert observe(work / "path-out") == ["headers 7", "1.3.2"]
    assert run(native, "--print-rpath", "path-out").stdout == (work / "path").read_bytes() + b"\n"
    run(native, "--build-resolution-cache", "--output", "hello-cache", hello)
    assert run(work / "hello-cache").stdout == run(hello).stdout == b"Hello, world!\n"
    def table(path):
        b = path.read_bytes()
        return struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
    assert table(hello) == (64, 9) and table(work / "hello-cache") == (196608, 10)
    for name in ("source", "cache", "path-out", "hello-cache"):
        fingerprint(name)

    run(native, "--set-rpath", "$ORIGIN/" + "lib/" * 40, "--output", "short", "source")
    assert table(work / "short") == (64, 6) and observe(work / "short") == ["headers 6", "1.3.2"]
    for section in (".metadata.example", ".note.nixos.ldcache"):
        run("objcopy", "--add-section", section + "=/dev/null", "source", "metadata")
        mod = (work / "metadata").read_bytes()
        assert mod[64:400] == (work / "source").read_bytes()[64:400]
        env["CACHE_ALTERNATE"] = "metadata"
        print(run("lean", "--load-dynlib=" + str(normal / "lib/libelf__editor_Editor.so"), str(here / "Probe.lean")).stdout.decode(), end="")
        del env["CACHE_ALTERNATE"]
        (work / "dest").write_bytes(b"keep")
        p = run(native, "--build-resolution-cache", "--output", "dest", "metadata", ok=False)
        certify("metadata", "dest", "yes" if section == ".metadata.example" else "no")
        if section == ".metadata.example":
            assert p.returncode == 0 and observe(work / "dest")[-1] == "1.3.2"
        else:
            assert p.returncode == 1 and b"already present" in p.stderr and (work / "dest").read_bytes() == b"keep"

    run("objcopy", "--add-symbol", "package_section_count=.text:0,local,object", "source", "symbol")
    original = (work / "symbol").read_bytes()
    sht = struct.unpack_from("<Q", original, 40)[0]
    count = struct.unpack_from("<H", original, 60)[0]
    rows = [struct.unpack_from("<IIQQQQIIQQ", original, sht + k*64) for k in range(count)]
    symbols, = [r for r in rows if r[1] == 2]
    strings = rows[symbols[6]][4]
    slot, = [p for p in range(symbols[4], symbols[4]+symbols[5], 24)
             if original.startswith(b"package_section_count\0", strings+struct.unpack_from("<I",original,p)[0])]
    for va in (60,61):
        name = "watch" + str(va)
        data = bytearray(original)
        struct.pack_into("<QQ",data,slot+8,va,1)
        (work / name).write_bytes(data)
        expected = "fixed %x %02x" % (va, data[va])
        assert expected in observe(work / name, str(va), "1")
        env["CACHE_ALTERNATE"] = name
        print(run("lean", "--load-dynlib=" + str(normal / "lib/libelf__editor_Editor.so"), str(here / "Probe.lean")).stdout.decode(), end="")
        del env["CACHE_ALTERNATE"]
        (work / "dest").write_bytes(b"keep")
        result = run(native, "--build-resolution-cache", "--output", "dest", name, ok=False)
        certify(name, "dest", "no" if va == 60 else "yes")
        if va == 60:
            assert result.returncode == 1 and b"cache metadata has another reader" in result.stderr
            assert (work / "dest").read_bytes() == b"keep"
        else:
            assert result.returncode == 0 and expected in observe(work / "dest", str(va), "1")
        print(name, expected, "status", result.returncode)

    provider = work / "provider"
    provider.mkdir()
    run(native, "--set-rpath", str(provider), "--output", "external", "source")
    shutil.copyfile(work / "external", work / "no-provider")
    missing = run(native, "--build-resolution-cache", "no-provider")
    assert b"no libraries resolved" in missing.stderr and (work / "no-provider").read_bytes() == (work / "external").read_bytes()
    for name in ("libc.so.6", "ld-linux-aarch64.so.1"):
        (provider / name).symlink_to(libc / name)
    run(native, "--build-resolution-cache", "--output", "with-provider", "external")
    certify("external", "with-provider", "yes")
    assert table(work / "with-provider") == (262144, 8) and observe(work / "with-provider")[-1] == "1.3.2"
