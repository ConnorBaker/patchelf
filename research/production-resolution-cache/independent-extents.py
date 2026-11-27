"""Separate the file inspector's PT_NOTE extent from the Nix glibc loader's extent."""
import os
from pathlib import Path
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
loader = runpy.run_path(str(HERE/"loader-resolution.py"))
shared = loader["shared"]
package = shared["package"]


def witnesses(src, other, outdir, nominal_width=124):
    raw = bytearray(src.read_bytes())
    named, slot, ph, mem = shared["bindings"](raw)
    packet = named[5]
    assert ph[5] == ph[6] == 124 and packet == 104
    assert len({named[4], ph[2], mem}) == 3
    old, new = map(os.fsencode, (shared["lib"], other))
    assert len(old) == len(new)
    for pos in [named[4], mem]:
        i = raw.index(b"="+old+b"\0", pos, pos+packet)+1
        raw[i:i+len(old)] = new
    # Changing the declared note's type makes its whole 124-byte payload foreign.
    struct.pack_into("<I", raw, ph[2]+8, 17)
    foreign = bytes(raw[ph[2]:ph[2]+ph[5]])
    tail = bytes(raw[mem+packet:mem+ph[6]])
    assert foreign.endswith(b"PKG\0keen") and tail.endswith(b"PKG\0keep")
    assert 0 < nominal_width <= len(foreign)
    struct.pack_into("<Q", raw, slot+32, nominal_width)
    foreign = foreign[:nominal_width]
    tag = "widths" if nominal_width == 124 else f"widths-{nominal_width}"
    before = outdir/f"{tag}-before.so"
    before.write_bytes(raw)
    sh, stride, ss = package["sections"](raw)
    sec = sh+ss.index(named)*stride
    raw[sec:sec+stride] = bytes(stride)
    raw[named[4]:named[4]+packet] = bytes(packet)
    # Leave the LOADs, nominal payload and p_filesz alone. Select the foreign
    # suffix in memory independently of the declared file range.
    struct.pack_into("<Q", raw, slot+16, ph[3]+packet)
    struct.pack_into("<Q", raw, slot+40, len(tail))
    after = outdir/f"{tag}-after.so"
    after.write_bytes(raw)
    assert shared["carriers"](before.read_bytes()) == shared["carriers"](after.read_bytes())
    assert shared["carriers"](after.read_bytes())[0] == foreign
    return before, after, ph[3]+packet, tail



def directory_aliases(before, after, outdir):
    """Let the named retirement touch or share the leading NULL section-header bytes."""
    src = before.read_bytes()
    named, _, _, _ = shared["bindings"](src)
    sh, stride, ss = package["sections"](src)
    pos, size = named[4:6]
    packet = src[pos:pos+size]
    assert size == 104 and packet[-4:] == bytes(4) and src[sh-size:sh+4] == bytes(size+4)
    for label, overlap, pad in [("apart", 0, 0), ("agrees", 4, 0), ("conflict", 4, 1)]:
        start = sh-size+overlap
        original, expected = bytearray(src), bytearray(after.read_bytes())
        original[start:start+size] = packet
        original[sh+3] = pad
        struct.pack_into("<Q", original, sh+ss.index(named)*stride+24, start)
        expected[pos:pos+size] = packet
        expected[start:start+size] = bytes(size)
        paths = outdir/(label+".so"), outdir/(label+"-out.so")
        paths[0].write_bytes(original)
        paths[1].write_bytes(expected)
        yield paths


def check(src, other, outdir, link, libc, helper, observe, nominal_width=124):
    before, after, addr, tail = witnesses(src, other, outdir, nominal_width)
    args = [link, "--library-path", libc, helper]
    start, provider, hits = loader["call"](args, before)
    end, fallback, later = loader["call"](args, after)
    assert provider == other and os.fsencode(other) in hits
    assert fallback == shared["lib"] and start != end and os.fsencode(other) not in later
    for f in [before, after]:
        dump = subprocess.check_output([observe, f, hex(addr), str(len(tail))]).splitlines()
        assert any(tail.hex().encode() in line for line in dump)
    return before, after
