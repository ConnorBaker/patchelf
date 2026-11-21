"""Run pinned ordinary editors and observe the mapped providers in live Bash processes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

BASH = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
STORE = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib")
LOADER = "ld-linux-aarch64.so.1"
PROVIDERS = {
    "libdl.so.2": "8c0ebee2b198622d06f2ab99ed9df4eebf45cb1c4f72cbc72ae56628bb783141",
    "libc.so.6": "a95ca041e36753018cd8be36132bcac9766682bb0fdc3a79f284d10012cc2199",
    LOADER: "564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1",
}
ORIGINAL = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
FORCED = "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"
LEAN = "24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
REQUEST = "$ORIGIN/../lib"
ENV = {"LC_ALL": "C", "PATH": os.defpath}
SHELL = 'printf "%s %s\\n" "$BASH_VERSION" "$((6 * 7))"; IFS= read -r done; [[ $done = release ]]'


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def wire(path, original=False):
    tags = subprocess.check_output(["readelf", "-Wd", path], text=True, env=ENV)
    phdr = subprocess.check_output(["readelf", "-Wl", path], text=True, env=ENV)
    needed = re.findall(r"\(NEEDED\).*?\[(.*?)\]", tags)
    paths = re.findall(r"\((RUNPATH|RPATH)\).*?\[(.*?)\]", tags)
    assert needed == list(PROVIDERS), needed
    assert paths and len(paths) == 1 and paths[0][1] == (str(STORE) if original else REQUEST)
    assert re.findall(r"Requesting program interpreter: (.*?)\]", phdr) == [str(STORE / LOADER)]
    raw = path.read_bytes()
    return {"sha256": sha(path), "needed": needed, "search": paths[0],
            "interpreter": str(STORE / LOADER),
            "old_directory_occurrences": raw.count(os.fsencode(STORE)),
            "nul_terminated_old_directory_occurrences": raw.count(os.fsencode(STORE) + b"\0")}


def copy_providers(dest):
    dest.mkdir(parents=True)
    for name, digest in PROVIDERS.items():
        source = STORE / name
        target = dest / name
        shutil.copy2(source, target)
        assert sha(target) == digest and not source.samefile(target)


def observe(root, exe, competing, expected, preload=None):
    env = dict(ENV)
    if competing:
        env["LD_LIBRARY_PATH"] = str(root / "competing")
    if preload:
        env["LD_PRELOAD"] = str(root / preload)
    with subprocess.Popen([exe, "--noprofile", "--norc", "-c", SHELL], cwd="/", env=env,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as child:
        try:
            ready = child.stdout.readline().strip()
            assert ready.endswith(" 42"), (ready, child.stderr.read() if not ready else "")
            proc = Path("/proc") / str(child.pid)
            assert (proc / "exe").samefile(exe)
            auxv = dict(struct.iter_unpack("<QQ", (proc / "auxv").read_bytes()))
            assert auxv[23] == 0  # AT_SECURE
            mapped = {}
            base_owner = None
            for line in (proc / "maps").read_text().splitlines():
                cols = line.split(maxsplit=5)
                if len(cols) != 6 or not cols[5].startswith("/"):
                    continue
                path = Path(cols[5])
                stat = path.stat()
                device = tuple(int(n, 16) for n in cols[3].split(":"))
                assert device == (os.major(stat.st_dev), os.minor(stat.st_dev))
                assert int(cols[4]) == stat.st_ino
                lo, hi = (int(n, 16) for n in cols[0].split("-"))
                if lo <= auxv[7] < hi:  # AT_BASE
                    base_owner = path
                mapped.setdefault(path.name, set()).add(path)
            assert base_owner == STORE / LOADER, base_owner
            for name in PROVIDERS:
                assert mapped[name] == {expected[name] / name}, (exe, name, mapped[name], expected)
            assert set(mapped) == {*PROVIDERS, exe.name}, mapped
            stdout, stderr = child.communicate("release\n", timeout=10)
            assert (child.returncode, stdout, stderr) == (0, "", "")
        finally:
            if child.poll() is None:
                child.kill()
    def label(path):
        return str(path.relative_to(root)) if path.is_relative_to(root) else str(path)
    private = [name for name in PROVIDERS if (exe.parent.parent / "lib" / name).exists()]
    return {"available_in_package": private, "image": label(exe), "ld_library_path": "competing" if competing else None,
            "preload": preload, "bash_result": ready, "exit": 0, "at_secure": 0, "at_base_file": str(base_owner),
            "mapped": [label(expected[name] / name) for name in PROVIDERS]}


def exercise(root, native, upstream):
    assert sha(BASH) == ORIGINAL and sha(upstream) == UPSTREAM
    if native.suffix == ".zst":
        binary = root / "native"
        with binary.open("xb") as stream:
            subprocess.run(["zstd", "-dc", native], stdout=stream, check=True)
        binary.chmod(0o700)
        native = binary
    assert sha(native) == LEAN
    original = wire(BASH, True)
    assert original["search"][0] == "RUNPATH"
    assert (original["old_directory_occurrences"], original["nul_terminated_old_directory_occurrences"]) == (2, 1)
    prefix = root / "original-location"
    bindir = prefix / "bin"
    bindir.mkdir(parents=True)
    shutil.copy2(BASH, bindir / "bash-original")
    copy_providers(prefix / "lib")
    copy_providers(root / "competing")
    for name in PROVIDERS:
        files = [area / name for area in (STORE, prefix / "lib", root / "competing")]
        assert len({(p.stat().st_dev, p.stat().st_ino) for p in files}) == 3
    results = {"wire": {"source": original}, "runs": []}
    editors = {"lean": native, "upstream": upstream}
    for editor, tool in editors.items():
        for mode, extra in [("RPATH", ["--force-rpath"]), ("RUNPATH", [])]:
            out = bindir / f"bash-{editor}-{mode}"
            subprocess.run([tool, *extra, "--set-rpath", REQUEST, "--output", out, BASH], check=True, env=ENV)
            row = wire(out)
            assert row["search"][0] == mode
            if mode == "RPATH":
                assert row["sha256"] == FORCED
            assert (row["old_directory_occurrences"], row["nul_terminated_old_directory_occurrences"]) == (1, 0)
            results["wire"][out.name] = row
            assert sha(BASH) == ORIGINAL
    for mode in ["RPATH", "RUNPATH"]:
        assert (bindir / f"bash-lean-{mode}").read_bytes() == (bindir / f"bash-upstream-{mode}").read_bytes()
    for location in [prefix, root / "moved" / "deeper" / "prefix"]:
        if location != prefix:
            location.parent.mkdir(parents=True)
            prefix.rename(location)
            assert not prefix.exists()
        for exe in sorted((location / "bin").iterdir()):
            for competing in [False, True]:
                if exe.name.endswith("-RPATH"):
                    directory = location / "lib"
                elif competing:
                    directory = root / "competing"
                else:
                    directory = STORE if exe.name.endswith("original") else location / "lib"
                expected = {name: STORE if name == LOADER else directory for name in PROVIDERS}
                results["runs"].append(observe(root, exe, competing, expected))
    # An already-loaded matching SONAME can satisfy a NEEDED without using RPATH.
    expected = {"libdl.so.2": root / "competing", "libc.so.6": location / "lib", LOADER: STORE}
    for editor in editors:
        exe = location / "bin" / f"bash-{editor}-RPATH"
        results["runs"].append(observe(root, exe, False, expected, preload="competing/libdl.so.2"))
    # A partial package can select providers in different directories in one process.
    (location / "lib" / "libdl.so.2").unlink()
    expected = {"libdl.so.2": root / "competing", "libc.so.6": location / "lib", LOADER: STORE}
    for editor in editors:
        exe = location / "bin" / f"bash-{editor}-RPATH"
        results["runs"].append(observe(root, exe, True, expected))
    results.update({"request": REQUEST, "editors": {"lean": LEAN, "upstream": UPSTREAM},
                    "providers_sha256": PROVIDERS, "source": str(BASH), "shell": SHELL,
                    "host": {"machine": os.uname().machine, "kernel": os.uname().release},
                    "readelf": subprocess.check_output(["readelf", "--version"], text=True).splitlines()[0]})
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True, help="pinned Lean executable, optionally zstd-compressed")
    parser.add_argument("--upstream", type=Path, required=True, help="pinned upstream master executable")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-bash-package-") as temporary:
        receipt = exercise(Path(temporary).resolve(), args.native.resolve(), args.upstream.resolve())
    if args.report:
        args.report.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{len(receipt['runs'])} native Bash processes matched their expected mapped providers")
