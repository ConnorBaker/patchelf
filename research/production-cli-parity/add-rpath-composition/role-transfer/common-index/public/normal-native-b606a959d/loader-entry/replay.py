"""Compare actual mapped startup reads and package processes on the pinned Nix loader."""
import argparse
import gzip
import hashlib
import json
import os
import platform
import re
import resource
import struct
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = Path.home() / ".cache/patchelf-research"
UPSTREAM = CACHE / "retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf"
NATIVE = json.loads((HERE.parent / "archive.json").read_text())
ARG = "$ORIGIN/../lib"
ROOT, DYNSZ = 0x2fe18, 416  # Compiled root VA 0x3fe18 maps to this file offset on all three.
ENV = {"PATH": os.defpath, "LC_ALL": "C"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def altered(data, *changes):
    out = bytearray(data)
    for offset, value in changes:
        assert offset + len(value) <= len(out)
        out[offset:offset + len(value)] = value
    return bytes(out)


def u64(data, i):
    return struct.unpack_from("<Q", data, i)[0]


def declared(data):
    assert data[:6] == b"\x7fELF\x02\x01" and u64(data, 24) == 0x20980
    offset = u64(data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    headers = [struct.unpack_from("<IIQQQQQQ", data, offset + i*stride) for i in range(count)]
    dynamic, = [h for h in headers if h[0] == 2]
    rows = []
    for i in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        tag, val = struct.unpack_from("<QQ", data, i)
        if tag == 0:
            break
        rows.append((tag, val))
    else:
        raise ValueError("unterminated PT_DYNAMIC")
    pool, = [val for tag, val in rows if tag == 5]
    size, = [val for tag, val in rows if tag == 10]
    load, = [h for h in headers if h[0] == 1 and h[3] <= pool and pool+size <= h[3]+h[5]]
    first = load[2] + pool - load[3]
    strings = data[first:first+size]
    names = [[tag, strings[value:strings.index(0, value)].decode()] for tag, value in rows if tag in (1, 15, 29)]
    return {"dynamic_va": hex(dynamic[3]), "path_and_needed": names}


def controls(src, lean, cpp):
    # These recipes are bound to the three exact checksums in the parent receipt.
    assert u64(lean, 0x2ff58) == 29 and u64(src, 0x2ff58) == 0
    assert u64(src, ROOT + 6 * 16) == 6 and u64(src, ROOT + 16) == 25
    neutral = (0x2ff58, struct.pack("<QQ", 24, 0))
    rows = (ROOT, src[ROOT:ROOT + DYNSZ])
    pool = (0x848, src[0x848:0xaf2])
    nominal = (0x308f4, bytes(0x31400 - 0x308f4))
    page = (0x308f4, bytes(0x32000 - 0x308f4))
    clean = altered(lean, neutral, page)
    both = altered(cpp, rows, pool)
    return {
        "source": src, "lean": lean, "cpp": cpp,
        "lean-clear-slot": altered(lean, (0x30e18, bytes(8))),
        "lean-neutral": altered(lean, neutral),
        "lean-zero-bss": altered(lean, nominal),
        "lean-neutral-zero-bss": altered(lean, neutral, nominal),
        "lean-clean": clean,
        "lean-clean-pltgot-byte": altered(clean, (0x30e18, lean[0x30e18:0x30e19])),
        "lean-clean-hash-byte": altered(clean, (0x30e20, lean[0x30e18:0x30e19])),
        "lean-clean-heap-byte": altered(clean, (0x31600, lean[0x31600:0x31601])),
        "cpp-old-pool": altered(cpp, pool),
        "cpp-old-rows": altered(cpp, rows),
        "cpp-both": both,
        "cpp-both-no-symtab": altered(both, (ROOT + 6 * 16, struct.pack("<Q", 24))),
        "cpp-both-no-init-array": altered(both, (ROOT + 16, struct.pack("<Q", 24))),
        "cpp-copy-requested-rows": altered(cpp, (ROOT, cpp[0x40a68:0x40a68 + 0x160])),
    }


def package(file, bash, src):
    # Keep the installed Bash and Nix store immutable. Change only PT_INTERP in a private guest.
    original = bash.read_bytes()
    ph, size, count = u64(original, 32), *struct.unpack_from("<HH", original, 54)
    interp, = [i for i in range(ph, ph + size * count, size) if struct.unpack_from("<I", original, i)[0] == 3]
    offset, length = u64(original, interp + 8), u64(original, interp + 32)
    assert original[offset:offset+length].rstrip(b"\0") == os.fsencode(src)
    name = os.fsencode(file)
    assert len(name) < length
    guest = file.parent / "guest"
    guest.write_bytes(altered(original, (offset, name.ljust(length, b"\0"))))
    guest.chmod(0o755)
    kernel = subprocess.run([guest, "--noprofile", "--norc", "-c", 'echo "$BASH_VERSION";exit 43'],
                            env=ENV, capture_output=True, text=True, timeout=10)
    rows = {"kernel_bash": [kernel.returncode, kernel.stdout, kernel.stderr.replace(str(file), "LOADER").replace(str(guest), "GUEST")]}
    for key, argv in [("version", ["--version"]), ("list", ["--list", bash]),
                      ("bash", [bash, "--noprofile", "--norc", "-c", 'echo "$BASH_VERSION";exit 43'])]:
        r = subprocess.run([file, *argv], env=ENV, timeout=10, capture_output=True, text=True)
        normalize = lambda s: re.sub(r"\(0x[0-9a-f]+\)", "(addr)", s.replace(str(file), "LOADER"))
        rows[key] = [r.returncode, normalize(r.stdout), normalize(r.stderr)]
    return rows


def traced(file, bash):
    argv = ["--list", bash] if file.name in ("lean-neutral-zero-bss", "lean-clean-heap-byte") else ["--version"]
    r = subprocess.run(["gdb", "-nx", "-nh", "-batch", "-iex", "set debuginfod enabled off",
                        "-x", HERE / "initial.py", "--args", file, *argv], cwd=file.parent,
                       env=ENV, capture_output=True, text=True, check=True, timeout=20)
    points = json.loads(next(line[6:] for line in r.stdout.splitlines() if line.startswith("TRACE ")))
    assert "pltgot" in points and "next" in points, (r.stdout, r.stderr)
    areas = {"code": (0x1c2d0, 0x20a20), "table": (0x3fe18, 0x3fe18+416),
             "zero": (0x408f4, 0x41400), "heap": (0x41400, 0x42000)}
    mem = {k: (file.parent / (k + ".bin")).read_bytes() for k in areas}
    assert all(len(mem[k]) == hi-lo for k, (lo, hi) in areas.items())
    tags = [u64(mem["table"], i) for i in range(0, DYNSZ, 16)]
    active = tags[:tags.index(0)] if 0 in tags else None
    return {"entry": "AT_ENTRY == initial PC", "code_sha": digest(mem["code"]),
            "compiled_root_416_sha": digest(mem["table"]),
            "paths": [t for t in active if t in (15, 29)] if active is not None else "no terminator in 416 bytes",
            "nonzero_nominal": sum(bool(x) for x in mem["zero"]),
            "nonzero_after_end": sum(bool(x) for x in mem["heap"]), "trace": points}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="already extracted, pinned native editor")
    parser.add_argument("--upstream", type=Path, default=UPSTREAM)
    args = parser.parse_args()
    assert platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with gzip.open(HERE.parent / "installed.json.gz") as fd:
        installed = json.load(fd)
    src, bash = Path(installed[14]["path"]), Path(installed[2]["path"])
    with tempfile.TemporaryDirectory(prefix="elf-loader-entry-") as tmp:
        d = Path(tmp)
        editor = args.lean
        if editor is None:
            editor = d / "editor"
            archive = CACHE / "verified-native" / NATIVE["native"] / "patchelf.zst"
            assert digest(archive.read_bytes()) == NATIVE["compressed"]
            with editor.open("wb") as fd:
                subprocess.run(["zstd", "-dc", archive], stdout=fd, check=True)
            editor.chmod(0o755)
        assert digest(editor.read_bytes()) == NATIVE["native"]
        assert digest(args.upstream.read_bytes()) == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
        for tool, key in [(editor, "candidate"), (args.upstream, "upstream")]:
            subprocess.run([tool, "--add-rpath", ARG, "--output", d/key, src], env=ENV, check=True)
            assert digest((d/key).read_bytes()) == installed[14][key]["add"]["sha"]
        assert digest(src.read_bytes()) == "564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1"
        rows = {}
        for name, data in controls(src.read_bytes(), (d/"candidate").read_bytes(), (d/"upstream").read_bytes()).items():
            f = d / name
            f.write_bytes(data)
            f.chmod(0o755)
            path = subprocess.check_output([args.upstream, "--print-rpath", f], env=ENV, text=True).strip()
            rows[name] = {"sha": digest(data), "public_path": path, "declared": declared(data), "processes": package(f, bash, src),
                          "initial_and_trace": traced(f, bash)}
        output = {"bash": str(bash), "bash_sha": digest(bash.read_bytes()), "loader": str(src), "cases": rows}
        print(json.dumps(output, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
