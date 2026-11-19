#!/bin/sh -eu
# Read both the named string and its separately advertised program interval.
cd "$(dirname "$0")/.."
scratch="$PWD/scratch/60-cli-interpreter-views"
mkdir -p "$scratch"
: "${PATCHELF_BIN:=$PWD/../.lake/build/bin/patchelf}"
root="$PWD/../.."
if [ "$(uname -s)" != Linux ] || ! command -v "${CC:-cc}" >/dev/null; then exit 77; fi
"${CC:-cc}" -nostdlib -pie -Wl,--build-id -Wl,-T,"$root/tests/contiguous-note-sections.ld" \
  "$root/tests/contiguous-note-sections.s" -o "$scratch/source"
python3 - "$PATCHELF_BIN" "$root/tests/empty-note" "$scratch" <<'PY'
from pathlib import Path
import shutil
import struct
import subprocess
import sys

cli, packed, scratch = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
request = "/tmp/ld.so"
text = request.encode() + b"\0"


def rows(buf):
    phoff, shoff = struct.unpack_from("<QQ", buf, 32)
    _, pn, _, sn, names = struct.unpack_from("<5H", buf, 54)
    ph = list(struct.iter_unpack("<II6Q", buf[phoff:phoff + 56*pn]))
    sh = list(struct.iter_unpack("<II4QII2Q", buf[shoff:shoff + 64*sn]))
    names_off = sh[names][4]
    section, = [s for s in sh if buf[names_off+s[0]:].split(b"\0", 1)[0] == b".interp"]
    return phoff, ph, section


def check(src, name):
    before = src.read_bytes()
    _, source_ph, _ = rows(before)
    dest = scratch / name
    dest.unlink(missing_ok=True)
    subprocess.run([cli, "--set-interpreter", request, "--output", dest, src], check=True)
    assert src.read_bytes() == before
    after = dest.read_bytes()
    _, ph, section = rows(after)
    interp, = [p for p in ph if p[0] == 3]
    assert (interp[2], interp[3], interp[5]) == (section[4], section[3], section[5])
    assert after[interp[2]:interp[2]+interp[5]].split(b"\0", 1)[0] == text[:-1]
    assert subprocess.check_output([cli, "--print-interpreter", dest]) == text[:-1] + b"\n"
    assert list(filter(lambda p: p[0] != 3, ph)) == list(filter(lambda p: p[0] != 3, source_ph))
    for kind, _, off, _, _, size, _, _ in source_ph:
        if kind == 4:
            assert after[off:off+size] == before[off:off+size]


check(packed, "empty-edited")
# The incongruent LOAD on this source has no memory or file extent. Giving
# it one byte of memory makes its original congruence binding observable.
packed_bytes = bytearray(packed.read_bytes())
phoff, packed_ph, _ = rows(packed_bytes)
empty_i, = [i for i, p in enumerate(packed_ph) if p[0] == 1 and p[5] == p[6] == 0]
struct.pack_into("<Q", packed_bytes, phoff + 56*empty_i + 40, 1)
active = scratch / "nonempty-incongruent-load"
active.write_bytes(packed_bytes)
result = subprocess.run([cli, "--set-interpreter", request, active], capture_output=True)
assert result.returncode != 0 and b"congruence" in result.stderr
assert active.read_bytes() == packed_bytes
# Exercise the default destination independently of --output. A request
# string and an output filename can both be valid relative paths.
inplace = scratch / "in-place"
shutil.copyfile(packed, inplace)
alternate = scratch / "ld-case60.so"
alternate.unlink(missing_ok=True)
subprocess.run([cli, "--set-interpreter", alternate.name, inplace.name], cwd=scratch, check=True)
assert not alternate.exists()
assert subprocess.check_output([cli, "--print-interpreter", inplace]) == b"ld-case60.so\n"

source = scratch / "source"
source_bytes = source.read_bytes()
if source_bytes[4:6] != b"\x02\x01":
    sys.exit(77)
phoff, ph, section = rows(source_bytes)
interp, = [p for p in ph if p[0] == 3]
if interp[2] >= section[4]:
    print("SKIP: linker did not place a prefix in PT_INTERP", file=sys.stderr)
    sys.exit(77)
check(source, "prefix-edited")
# A program-only NOTE elects one byte within the named string.
index = next(i for i, p in enumerate(ph) if p[0] == 4)
for n, keep in ((0, True), (1, False)):
    altered = bytearray(source_bytes)
    struct.pack_into("<II6Q", altered, phoff + 56*index, 4, 4, section[4]+n,
                     section[3]+n, section[3]+n, 1, 1, 1)
    sample = scratch / f"program-note-{n}"
    sample.write_bytes(altered)
    if keep:
        check(sample, "equal-note")
    else:
        dest = scratch / "conflicting-note"
        dest.unlink(missing_ok=True)
        result = subprocess.run([cli, "--set-interpreter", request, "--output", dest, sample],
                                capture_output=True)
        assert result.returncode != 0 and b"another program payload" in result.stderr
        assert not dest.exists() and sample.read_bytes() == altered
PY
