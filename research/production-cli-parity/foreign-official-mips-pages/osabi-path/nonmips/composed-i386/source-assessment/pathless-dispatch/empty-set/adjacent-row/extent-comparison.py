"""Compare three independently varied DYNAMIC sizes through the ordinary CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory


def digest(data):
    return hashlib.sha256(data).hexdigest()


def word(data, pos):
    return struct.unpack_from("<I", data, pos)[0]


def headers(data):
    phoff, shoff = struct.unpack_from("<II", data, 28)
    phsize, phnum, shsize, shnum = struct.unpack_from("<4H", data, 42)
    programs = [phoff + i * phsize for i in range(phnum)]
    sections = [shoff + i * shsize for i in range(shnum)]
    dynamic, = [p for p in programs if word(data, p) == 2]
    section, = [s for s in sections if word(data, s + 4) == 6]
    return programs, sections, dynamic, section


def observe(data):
    progs, sections, ph, sh = headers(data)

    def rows(pos, extent):
        result = []
        for offset in range(pos, pos + extent - 7, 8):
            tag, value = struct.unpack_from("<II", data, offset)
            if tag == 0:
                return result
            result.append((tag, value))
        raise ValueError("no terminator within declared extent")

    def names(table, pool):
        return [(tag, data[pool + val:data.index(0, pool + val)].hex())
                for tag, val in table if tag in (1, 14, 15, 29, 0x7ffffffd,
                                                  0x7fffffff, 0x6ffffefa,
                                                  0x6ffffefb, 0x6ffffefc)]

    def mapped(addr):
        return next(word(data, p + 4) + addr - word(data, p + 8) for p in progs
                    if word(data, p) == 1 and
                    word(data, p + 8) <= addr < word(data, p + 8) + word(data, p + 16))

    linked = rows(word(data, sh + 16), word(data, sh + 20))
    actual = rows(mapped(word(data, ph + 8)), word(data, ph + 16))
    pool, = [value for tag, value in actual if tag == 5]
    return [names(linked, word(data, sections[word(data, sh + 24)] + 16)),
            names(actual, mapped(pool))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["source", "upstream", "native", "prior", "trial", "lean", "lower", "qemu",
                "guest", "receipt"]:
        parser.add_argument("--" + arg, required=True, type=Path)
    args = parser.parse_args()
    src = args.source.read_bytes()
    assert digest(src) == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    programs, sections, ph, sh = headers(src)
    fields = (ph + 16, ph + 20, sh + 20)
    assert [word(src, f) for f in fields] == [240] * 3
    commands = {"upstream": [args.upstream], "prior": [args.prior], "native": [args.native],
                "trial": [args.lean, "--run", args.trial / "MainTrial.lean"]}
    env = dict(os.environ, LEAN_PATH=f"{args.trial / 'run'}:{args.lower}")
    cases = []
    with TemporaryDirectory() as scratch:
        work = Path(scratch)
        (work / "libs").mkdir()
        (work / "libs/libc.so.6").symlink_to(args.guest / "lib/libc.so.6")
        for sizes in [(200, 200, 200), (208, 208, 208), (240, 240, 240), (200, 208, 200),
                      (208, 208, 200), (200, 200, 208), (200, 208, 208), (208, 240, 200)]:
            data = bytearray(src)
            for pos, size in zip(fields, sizes):
                struct.pack_into("<I", data, pos, size)
            input_file = work / "original"
            input_file.write_bytes(data)
            input_file.chmod(0o755)
            original = observe(data)
            assert original == observe(src)
            for force in [False, True]:
                target = (15 if force else 29, b"$ORIGIN/libs".hex())
                for name, cmd in commands.items():
                    out = work / "output"
                    out.write_bytes(b"sentinel")
                    out.chmod(0o755)
                    result = subprocess.run([*cmd, "--set-os-abi", "linux",
                                             *(["--force-rpath"] if force else []),
                                             "--set-rpath", "$ORIGIN/libs", "--output", out,
                                             input_file], cwd=args.trial, env=env, capture_output=True)
                    emitted = out.read_bytes()
                    record = dict(sizes=sizes, force=force, editor=name, status=result.returncode,
                                  stderr=result.stderr.decode().replace(str(work), "<work>").strip(),
                                  size=len(emitted), sha256=digest(emitted))
                    assert input_file.read_bytes() == data
                    if result.returncode == 0:
                        actual = observe(emitted)
                        for old, new in zip(original, actual):
                            assert [pair for pair in new if pair[0] in (15, 29)] == [target]
                            assert [pair for pair in new if pair[0] not in (15, 29)] == old
                        assert emitted[7] == 3
                        run = subprocess.run([args.qemu, "-L", args.guest, out], capture_output=True)
                        listing = subprocess.run([args.qemu, args.guest / "lib/ld-linux.so.2",
                                                  "--list", out], capture_output=True)
                        assert run.returncode == 0 and run.stdout.strip() == b"Hello world"
                        assert listing.returncode == 0 and str(work / "libs/libc.so.6").encode() in listing.stdout
                        record.update(hello=True, local_provider=True, role_count=len(actual))
                    else:
                        assert emitted == b"sentinel"
                    cases.append(record)
    args.receipt.write_text(json.dumps(dict(fields=fields,
        binary_hashes={key: digest(Path(cmd[0]).read_bytes()) for key, cmd in commands.items()},
        cases=cases), indent=2) + "\n")


if __name__ == "__main__":
    main()
