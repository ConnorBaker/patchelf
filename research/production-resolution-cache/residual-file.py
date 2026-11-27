"""Construct and run the occurrence-selected erasure of the installed zlib package."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
p = runpy.run_path(str(HERE / "package-observation.py"))
run = p["run"]
rows = p["rows"]


def check(d, tool, lib, env, reference):
    receipt = p["compare"](d, tool, tool, lib)
    provider = receipt["version"].encode()
    out = d / "edited.so"
    raw = out.read_bytes()
    sh, stride, ss = p["sections"](raw)
    named = dict(p["fixture"]["sections"](raw))[p["CACHE"].encode()]
    slot = sh + ss.index(named)*stride
    packet = raw[named[4]:named[4]+named[5]]
    split = bytearray(raw)
    split.extend(bytes(-len(raw) % named[8]))
    struct.pack_into("<Q", split, slot+24, len(split))
    split.extend(packet)
    (d/"split.so").write_bytes(split)
    padded = bytearray(split)
    assert len(packet) == 104 and packet[-1] == 0
    padded[-1] = 90
    (d/"padded.so").write_bytes(padded)
    runpy.run_path(str(HERE/"record-origin.py"))["exercise"](out, rows, slot, packet, provider, env)
    original = bytearray((d/"front.so").read_bytes())
    notes = [(at,p) for at,p in rows(original) if p[0] == 4]
    (first,a),(second,b) = notes
    assert a[7] == 4 and b[7] == 8
    start = a[2]
    stream = original[start:start+a[5]]
    foreign = stream[:-len(packet)]
    assert stream == foreign+packet
    for name, body in [("leading",packet+foreign), ("interior",foreign[:20]+packet+foreign[20:])]:
        moved = original.copy()
        moved[start:start+len(stream)] = body
        (d/(name+".so")).write_bytes(moved)
    # The same interior occurrence has two distinct foreign continuations.
    detached = bytearray((d/"interior.so").read_bytes())
    copied = detached[start:start+len(stream)]
    copied[-1] ^= 1  # Last byte of only the nominal GNU build ID.
    detached.extend(bytes(-len(detached) % 8))
    detached_origin = len(detached)
    struct.pack_into("<Q",detached,first+8,detached_origin)
    detached.extend(copied)
    (d/"detached-interior.so").write_bytes(detached)
    shared = original.copy()
    struct.pack_into("<QQQ",shared,second+8,*a[2:5])
    (d/"shared.so").write_bytes(shared)
    struct.pack_into("<QQ",shared,slot+16,a[3]+len(foreign),start+len(foreign))
    (d/"shared-owned.so").write_bytes(shared)
    cmd = ["lean","--run",HERE/"ResidualFileCheck.lean"]
    env = dict(env,ELF_RESIDUAL=str(d))
    def bind(*labels, held=None, refused=False, clear=True, width=False, marker=None):
        e = env.copy()
        if held is not None: e["ELF_HELD_BYTE"] = str(held)
        if not clear: e["ELF_KEEP_NAMED_BYTES"] = "1"
        if marker is not None: e["ELF_NOTE_MARKER"] = marker.decode("ascii")
        result = subprocess.run(cmd+list(labels),env=e,
                                capture_output=True,text=True)
        if refused or width:
            reason = "incompatible widths=true" if width else "room=false, agreement=true"
            assert result.returncode and reason in result.stderr+result.stdout, result
        elif result.returncode:
            raise RuntimeError(result.stderr+result.stdout)
    cache_va, = [ph[3]+ph[5]-len(packet) for _,ph in rows(raw) if ph[0] == 4 and
                 raw[ph[2]:ph[2]+ph[5]].endswith(packet)]
    runpy.run_path(str(HERE/"nominal-copy.py"))["exercise"](out,rows,cache_va,packet,env)
    spare = next(at for at,ph in rows(raw) if ph[0] == 0x6474e550)
    for label, n in [("nominal-only",len(packet)),("already-empty",0)]:
        altered = bytearray(raw)
        struct.pack_into("<IIQQQQQQ",altered,spare,4,4,named[4],cache_va,cache_va,n,0,4)
        (d/(label+".so")).write_bytes(altered)
    cases = ["edited","split","padded","front","back","leading","interior","detached-interior","shared","copied-nominal","nominal-only","already-empty"]
    if (d/"copied-prefix.so").exists():
        cases.append("copied-prefix")
    bind(*cases)
    runpy.run_path(str(HERE/"width-control.py"))["exercise"](out,rows,cache_va,packet,env)
    bind("different-nominal",width=True)
    assert not (d/"different-nominal-actual.so").exists()
    def segments(data):
        return [data[p[2]:p[2]+p[5]] for _,p in rows(data) if p[0] == 4]
    for name in cases:
        src, result = (d/(name+s+".so") for s in ("","-actual"))
        source, data = src.read_bytes(), result.read_bytes()
        row = dict(p["fixture"]["sections"](source))[p["CACHE"].encode()]
        assert data[row[4]:row[4]+row[5]] == bytes(row[5])
        assert p["named"](result,p["CACHE"]) is None
        assert run(d/"call",result).split() == [provider, os.fsencode(lib)]
        assert run(d/"call",result,"declared").strip() == b"42"
        diagnostic = bytearray(data)
        struct.pack_into("<Q",diagnostic,40,0)
        struct.pack_into("<HH",diagnostic,60,0,0)
        note_input = d/"program-notes"
        note_input.write_bytes(diagnostic)
        report = subprocess.run(["readelf","-nW",note_input],capture_output=True)
        if name == "already-empty":
            assert report.returncode in (0,1) and b"\n  GNU " in report.stdout and not report.stderr
        else:
            report.check_returncode()
        assert b"\n  NixOS " not in report.stdout
        lines = run(d/"observe",result).splitlines()
        memory = [bytes.fromhex(line.split(b" ",3)[3].decode()) for line in lines if line.startswith(b"segment 4 ")]
        expected = [stream,foreign] if name == "back" else [foreign,stream]
        expected_live = expected
        if name in ("edited","split","padded","copied-nominal","copied-prefix","nominal-only","already-empty"):
            def withdraw(readings):
                return [b[:-len(packet)] if b.endswith(packet) else b for b in readings if b != packet]
            original = run(d/"observe",src).splitlines()
            expected_live = withdraw([bytes.fromhex(l.split(b" ",3)[3].decode()) for l in original if l.startswith(b"segment 4 ")])
            expected = withdraw(segments(source))
            assert (expected != expected_live) == (name == "copied-prefix")
        if name == "detached-interior":
            expected = [foreign[:-1]+bytes([foreign[-1]^1]),stream]
            assert expected_live == [foreign,stream]
        assert segments(data) == expected and memory == expected_live, name
        if name in ("leading","interior"):
            elected = next(p for _,p in rows(data) if p[0] == 4)
            assert elected[2:5] == tuple(v + (len(packet) if name == "leading" else 0) for v in a[2:5])
    # The changed first byte after the retained 20-byte prefix vetoes each
    # backing independently; its previous neighbor survives both writes.
    detached_result = d/"detached-interior-actual.so"
    detached_result.unlink()
    for origin in [start,detached_origin]:
        bind("detached-interior",held=origin+20,refused=True)
        assert not detached_result.exists()
    bind("detached-interior",held=detached_origin+19)
    key, register = reference
    old = lib.parents[1].name[:32].encode()
    for label, offset, original in [("stock-marker",named[4],raw), ("shared-owned",start+len(foreign),shared)]:
        marked = bytearray(original)
        assert marked.count(key) == 0 and packet.count(old) == 1
        at = offset + packet.index(old)
        marked[at:at+32] = key
        src, result = (d/(label+t+".so") for t in ("","-actual"))
        src.write_bytes(marked)
        assert register(src) and not register(src,admit=False)
        if label == "shared-owned":
            bind(label,refused=True)
            assert not result.exists()
        else:
            bind(label)
            assert not register(result) and key not in result.read_bytes()
        bind(label,clear=False,marker=key)
        assert register(result) and not register(result,admit=False) and result.read_bytes().count(key) == 1
        assert p["named"](result,p["CACHE"]) is None and run(d/"call",result).split() == [provider,os.fsencode(lib)]
        if label == "shared-owned":
            modified = bytearray(stream)
            i = len(foreign)+packet.index(old)
            modified[i:i+32] = key
            assert segments(result.read_bytes()) == [foreign,bytes(modified)]
            live = run(d/"observe",result).splitlines()
            assert [bytes.fromhex(l.split(b" ",3)[3].decode()) for l in live if l.startswith(b"segment 4 ")] == [foreign,bytes(modified)]
    (d/"shared-actual.so").unlink()
    bind("shared",held=first+32,refused=True)
    assert not (d/"shared-actual.so").exists()
    bind("shared",held=first+33)
    print(f"{tool.name}: {', '.join(cases)}; opaque and directory-byte vetoes; {provider.decode()}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tools",nargs="+",type=Path)
    cli.add_argument("--zlib",type=Path,default=p["fixture"]["NIX"]/"libz.so.1")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="elf-residual-realization-") as tmp:
        scratch = Path(tmp)
        theory = HERE.parents[1]/"theory"
        base = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=theory,text=True).strip()
        batteries = HERE.parents[1]/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(scratch),str(batteries),base]))
        for name in ["ELF_CONTRIBUTION","ELF_KEEP_NAMED_BYTES","ELF_HELD_BYTE","ELF_NOTE_MARKER"]:
            env.pop(name,None)
        for mod in ["NoteProjection","OccurrenceErase","CarrierEvaluation","CarrierWidth","ResidualPlan","CarrierHeader","ResidualFile"]:
            subprocess.run(["lean","-DwarningAsError=true","--root="+str(HERE),"-o",scratch/(mod+".olean"),HERE/(mod+".lean")],env=env,check=True)
        subprocess.run(["leanchecker","--fresh","ResidualFile"],env=env,check=True)
        reference = runpy.run_path(str(HERE/"residual-nix.py"))["registrar"](scratch/"nix")
        for i,tool in enumerate(args.tools):
            d = scratch/str(i)
            d.mkdir()
            check(d,tool.resolve(),args.zlib.absolute(),env,reference)
