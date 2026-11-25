"""Compare the path and flags read by the Ubuntu interpreter and a freestanding package."""
import gzip
import hashlib
import json
import os
import resource
import shutil
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
RECEIPT = REPO / "research/compact-editor/active-table-source/lld-first/conda-release/shrink.json.gz"
SELECTED = REPO / "editor/.lake/build/bin/patchelf"
LOADER = Path("/usr/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1")
REQUEST = "$ORIGIN/lib"
CASES = {
    "runpath": ["--set-rpath", REQUEST],
    "rpath": ["--force-rpath", "--set-rpath", REQUEST],
    "flags": ["--no-default-lib"],
    "joint": ["--set-rpath", REQUEST, "--no-default-lib"],
}
ENV = {"PATH": os.defpath, "LC_ALL": "C"}


def run(*args, cwd=None, check=True):
    return subprocess.run(args, cwd=cwd, env=ENV, capture_output=True, check=check, timeout=60)


def sha(file):
    with file.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def header_rows(image):
    start, = struct.unpack_from("<Q", image, 32)
    stride, count = struct.unpack_from("<HH", image, 54)
    return [struct.unpack_from("<IIQQQQQQ", image, start + i*stride) for i in range(count)]


def observe(loader, guest):
    explicit = run(loader, guest, check=False)
    kernel = run(guest, check=False)
    assert (kernel.returncode, kernel.stdout, kernel.stderr) == (explicit.returncode, explicit.stdout, explicit.stderr)
    if not kernel.returncode:
        return kernel.stdout.decode().splitlines()
    if kernel.returncode == -11 and not kernel.stderr:
        return "SIGSEGV"
    assert kernel.returncode == 127 and kernel.stderr, kernel
    return kernel.stderr.decode().strip().replace(str(guest), "observer")


def freestanding(model):
    run("cc", "-Wall", "-Wextra", "-Werror", "-O2", "-fPIC", "-fno-stack-protector", "-DFREESTANDING",
        "-nostdlib", "-shared", "-Wl,-z,now,--hash-style=gnu,--build-id=none,-e,_start,-soname," + LOADER.name,
        HERE / "reader.c", "-o", model)


def trial(work):
    ref = json.loads(gzip.decompress(RECEIPT.read_bytes()))["subjects"]["reference"]
    for name, expected in ref["sources"].items():
        out = work / name
        out.write_bytes(run("git", "-C", REPO, "show", ref["commit"] + ":src/" + name).stdout)
        assert sha(out) == expected
    run(*ref["compile"], cwd=work)
    upstream = work / "patchelf"
    assert sha(upstream) == ref["editor_sha256"]
    assert sha(SELECTED) == "9b821eb7745a95e4d90eab96832c42ed20ed2a608b0fd9dbe5dbd0c3266a880f"
    loader, guest = work / "ld", work / "observer"
    run("cc", "-Wall", "-Wextra", "-Werror", "-O2", HERE / "reader.c", "-Wl,--dynamic-linker," + str(loader), "-o", guest)
    model = work / "freestanding" / LOADER.name
    model.parent.mkdir()
    freestanding(model)
    for source in (model, LOADER):
        image = source.read_bytes()
        assert image[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", image, 16) == (3, 183)
        assert struct.unpack_from("<Q", image, 24)[0] and all(p[0] != 3 for p in header_rows(image))
        assert run(SELECTED, "--print-soname", source).stdout == (LOADER.name+"\n").encode()
        flags, = [line for line in run("readelf", "-Wd", source).stdout.splitlines() if b"(FLAGS_1)" in line]
        assert flags.endswith(b"Flags: NOW")
    assert run(model, check=False).returncode == 40
    shutil.copy2(LOADER, loader)
    original = observe(loader, guest)
    assert original == ["link_map 0x3fe08 0 0x1 (absent)", "program_header 0x3fe08 0 0x1 (absent)"]
    results = {"loader": sha(LOADER), "glibc": run("dpkg-query", "-W", "-f=${Version}", "libc6").stdout.decode(),
               "same_soname": sha(model), "reader": sha(HERE / "reader.c"), "original": original,
               "lean": sha(SELECTED), "upstream": ref["commit"], "cpp": sha(upstream), "edits": {}}
    for label, tool in [("lean", SELECTED), ("upstream", upstream)]:
        for name, flags in CASES.items():
            for keep in (False, True):
                argv = (["--no-clobber-old-sections"] if keep else []) + flags
                record = {}
                for kind, src in [("glibc", LOADER), ("freestanding", model)]:
                    run(tool, *argv, "--output", loader, src)
                    loader.chmod(0o755)
                    output = sha(loader)
                    printed = run(tool, "--print-rpath", *argv, "--output", loader, src)
                    assert printed.stdout == b"\n" and output == sha(loader)
                    assert run(SELECTED, "--print-rpath", loader).stdout == ((REQUEST if name != "flags" else "") + "\n").encode()
                    record[kind] = {"sha": output, "consumer": observe(loader, guest) if kind == "glibc"
                                    else run(loader, check=False).returncode}
                results["edits"][label + "/" + name + ("/keep" if keep else "")] = record
    selected = results["edits"]
    for flag, code in [("runpath", 41), ("rpath", 41), ("flags", 42), ("joint", 43)]:
        plain, kept = (selected["lean/" + flag + s] for s in ("", "/keep"))
        assert plain["freestanding"]["consumer"] == code
        assert kept["freestanding"]["consumer"] == (42 if flag == "flags" else 40)
        assert isinstance(plain["glibc"]["consumer"], str)
        if flag == "flags":
            assert "DT_FLAGS_1" in kept["glibc"]["consumer"]
        else:
            link, phdr = kept["glibc"]["consumer"]
            assert link == original[0] and phdr.split()[1] != original[1].split()[1]
            assert phdr.split()[2:] == [str(15 if flag == "rpath" else 29), "0x801" if flag == "joint" else "0x1", REQUEST]
    return results


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-bootstrap-") as directory:
        print(json.dumps(trial(Path(directory)), indent=2))
