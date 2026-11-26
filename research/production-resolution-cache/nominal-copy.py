"""Elect a declared note by its own framing after moving only p_offset."""
from pathlib import Path
import runpy
import struct
import subprocess


def exercise(out, rows, va, packet, env):
    helpers = runpy.run_path(str(Path(__file__).with_name("package-observation.py")))
    run = helpers["run"]
    src = out.read_bytes()
    sh, stride, sections = helpers["sections"](src)
    named = dict(helpers["fixture"]["sections"](src))[helpers["CACHE"].encode()]
    cache_header = sh+sections.index(named)*stride
    slot, ph = next((slot,p) for slot,p in rows(src) if p[0] == 4 and p[3] <= va < p[3]+p[5])
    mapped = src[ph[2]:ph[2]+ph[5]]
    keep = va-ph[3]
    assert mapped[keep:] == packet

    def records(file):
        data = bytearray(file.read_bytes())
        struct.pack_into("<Q", data, 40, 0)
        struct.pack_into("<HH", data, 60, 0, 0)
        diag = out.parent/"nominal-readelf.so"
        diag.write_bytes(data)
        return [line.strip() for line in run("readelf","-nW",diag).splitlines()
                if line.lstrip().startswith((b"GNU ", b"NixOS "))]

    def cache_lines(listing):
        return [row for row in listing if row.startswith(b"NixOS ") and b"0x63a86cb6" in row]

    def carriers(output):
        result = []
        for line in output.splitlines():
            if line.startswith(b"segment 4 "):
                _, _, va, raw = line.split(b" ",3)
                result.append((int(va,16),bytes.fromhex(raw.decode())))
        return result

    original = records(out)
    live = run(out.parent/"observe",out)
    package = run(out.parent/"call",out)
    expected = [(addr,raw if addr != ph[3] else mapped[:keep]) for addr,raw in carriers(live)
                if addr != ph[3] or keep]
    for label in ["nominal","type"] + (["prefix"] if keep else []):
        copy = bytearray(mapped)
        if label == "prefix":
            copy[keep-1] ^= 1  # The last byte of the GNU build ID.
        if label == "type":
            struct.pack_into("<I",copy,keep+8,3)
        data = bytearray(src)
        data.extend(bytes(-len(data) % max(4,ph[7])))
        struct.pack_into("<Q",data,slot+8,len(data))
        data.extend(copy)
        file = out.parent/f"copied-{label}.so"
        file.write_bytes(data)
        actual = records(file)
        assert (actual == original) == (label == "nominal")
        assert len(cache_lines(original)) == 1
        assert cache_lines(actual) == ([] if label == "type" else cache_lines(original))
        assert run(out.parent/"observe",file) == live and run(out.parent/"call",file) == package
        if label == "type":
            continue  # width-control.py checks the obstruction for this genuinely foreign record.
        struct.pack_into("<II",data,cache_header,0,0)
        struct.pack_into("<QQ",data,slot+32,keep,keep)
        if not keep:
            struct.pack_into("<I",data,slot,0)
        erased = file.with_stem(file.stem+"-erased")
        erased.write_bytes(data)
        assert records(erased) == [row for row in actual if row.startswith(b"GNU ")]
        assert carriers(run(out.parent/"observe",erased)) == expected
        assert run(out.parent/"call",erased) == package
        subprocess.run(["lean","--run",Path(__file__).with_name("NominalCopy.lean").resolve(),
                        out,file,erased,label],env=env,check=True)

    data = bytearray(src)
    spare = next(slot for slot,p in rows(src) if p[0] == 0x6474e550)
    struct.pack_into("<IIQQQQQQ",data,spare,4,4,named[4],0,0,len(packet),0,4)
    file = out.parent/"nominal-only.so"
    file.write_bytes(data)
    assert len(cache_lines(records(file))) == 2 and run(out.parent/"call",file) == package
    at_zero, = [raw for addr,raw in carriers(run(out.parent/"observe",file)) if addr == 0]
    assert at_zero.startswith(b"\x7fELF") and len(at_zero) == len(packet)
