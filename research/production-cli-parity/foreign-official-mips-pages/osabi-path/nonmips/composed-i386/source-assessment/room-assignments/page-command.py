"""Compare the original package's LOAD permissions, grouped CLI and relocated guest."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, **kwargs):
    return subprocess.run(args, capture_output=True, **kwargs)


def compare(args, work):
    original = work / "original"
    original.write_bytes(subprocess.check_output([
        "git", "-C", args.repo, "show",
        "2b4b49d36b62690860414dd127f567be4f1f3208:tests/no-rpath-prebuild/no-rpath-i386",
    ]))
    source_hash = digest(original)
    assert source_hash == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    source = original.read_bytes()
    offset = struct.unpack_from("<I", source, 28)[0]
    count = struct.unpack_from("<H", source, 44)[0]
    loads = [row for row in struct.iter_unpack("<8I", source[offset:offset + count * 32]) if row[0] == 1]
    rx, rw = loads
    start = rx[2] + rx[4]
    observations = {"original": source_hash, "tools": {}, "pages": {}, "runs": []}
    for name in ["candidate", "reference", "qemu"]:
        observations["tools"][name] = digest(getattr(args, name))
    guest = work / "guest"
    (guest / "lib").mkdir(parents=True)
    shutil.copy2(args.lib / "ld-linux.so.2", guest / "lib")
    for lib in ["ld-linux.so.2", "libc.so.6"]:
        observations["tools"][lib] = digest(args.lib / lib)
    for page in [4096, 8192, 33554432]:
        rw_low = rw[2] // page * page
        rw_high = ((rw[2] + rw[5] + page - 1) // page) * page
        overlap = start < rw_high and rw_low < start + 87
        observations["pages"][page] = {"rounded_rw": [rw_low, rw_high],
                                       "new_virtual_pool": [start, start + 87], "overlap": overlap}
        for implementation in ["candidate", "reference"]:
            if implementation == "reference" and page > 8192:
                continue
            for force in [False, True]:
                with tempfile.TemporaryDirectory(dir=work) as temp:
                    root = Path(temp)
                    package = root / "package"
                    libs = package / "libs"
                    libs.mkdir(parents=True)
                    out = package / "app"
                    out.write_bytes(b"sentinel")
                    out.chmod(0o640)
                    request = ["--set-rpath", "$ORIGIN/libs", "--set-os-abi", "linux"]
                    cmd = [getattr(args, implementation), "--page-size", str(page),
                           *(["--force-rpath"] if force else []), *request, "--output", out, original]
                    result = run(cmd)
                    assert digest(original) == source_hash and out.stat().st_mode & 0o777 == 0o640
                    record = {"implementation": implementation, "page": page, "forced": force,
                              "status": result.returncode, "message": result.stderr.decode().strip(),
                              "bytes": out.stat().st_size, "output": digest(out)}
                    observations["runs"].append(record)
                    if implementation == "candidate" and page > 4096:
                        error = ("rounded LOAD collision" if page == 8192
                                 else "insertion exceeds supported backing budget")
                        assert result.returncode == 1 and result.stderr.decode().strip() == "patchelf: " + error
                        assert out.read_bytes() == b"sentinel"
                        continue
                    assert result.returncode == 0 and out.read_bytes()[7] == 3
                    shape = run(["readelf", "-dW", out], check=True).stdout.decode()
                    assert (("(RPATH)" if force else "(RUNPATH)") in shape and "$ORIGIN/libs" in shape)
                    shutil.copy2(args.lib / "libc.so.6", libs)
                    out.chmod(0o755)
                    relocated = root / "relocated"
                    package.rename(relocated)
                    invocation = [args.qemu, "-L", guest, relocated / "app"]
                    hit = run(invocation, env={"LC_ALL": "C"})
                    (relocated / "libs/libc.so.6").unlink()
                    miss = run(invocation, env={"LC_ALL": "C"})
                    assert (hit.returncode, hit.stdout) == (0, b"Hello world\n")
                    assert miss.returncode == 127 and b"libc.so.6" in miss.stderr
                    record.update(relocated=hit.returncode, withdrawn=miss.returncode)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["repo", "candidate", "reference", "qemu", "lib"]:
        parser.add_argument("--" + name, type=lambda x: Path(x).resolve(), required=True)
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(compare(parser.parse_args(), Path(tmp)), indent=2))
