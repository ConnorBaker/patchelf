"""Build the generalized slice and exercise the pool-index policy on actual source ELFs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def elf_fields(blob):
    if blob[:6] != b"\x7fELF\x02\x01":
        raise ValueError("fixture parser expects a little-endian ELF64 file")
    u = lambda fmt, off: struct.unpack_from("<" + fmt, blob, off)[0]
    phdrs = [u("Q", 32) + j*u("H", 54) for j in range(u("H", 56))]
    owner, = [p for p in phdrs if u("I", p) == 2]
    base = u("Q", owner+8)
    entries = []
    for j in range(u("Q", owner+32)//16):
        tag, val = struct.unpack_from("<QQ", blob, base+16*j)
        if tag == 0:
            break
        entries.append((tag, val))
    else:
        raise ValueError("missing source terminator")
    sections = [u("Q", 40) + j*u("H", 58) for j in range(u("H", 60))]
    dynamic, = [s for s in sections if u("I", s+4) == 6]
    pool = sections[u("I", dynamic+40)]
    pool_base, pool_size = u("Q", pool+24), u("Q", pool+32)
    pool_va = dict(entries)[5]
    mapped, = [u("Q", p+8)+pool_va-u("Q", p+16) for p in phdrs if u("I", p) == 1 and
               u("Q", p+16) <= pool_va and pool_va+dict(entries)[10] <= u("Q", p+16)+u("Q", p+32)]
    assert pool_base == mapped and pool_size == dict(entries)[10]
    return base, u("Q", owner+16), entries, dynamic, pool_base, pool_size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["lake", "mathlib", "parent", "scope", "bluetooth", "true", "ls", "out"]:
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--prebuilt", action="store_true", help="run literal controls using already verified new leaves")
    a = parser.parse_args()
    package = Path(__file__).resolve().parent
    a.out.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix="pool-slot-", dir=a.out.resolve()))
    stage = temporary / "imports"
    stage.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [stage, a.parent.resolve()])))
    for name in ["LD_AUDIT", "LD_PRELOAD", "LD_LIBRARY_PATH"]:
        env.pop(name, None)

    def lean(*args, err=None):
        proc = subprocess.run([a.lake.resolve(), "env", "lean", "-DmaxHeartbeats=200000", *args],
                              env=env, cwd=a.mathlib.resolve(), text=True, capture_output=True)
        log = proc.stdout+proc.stderr
        if err is None:
            if proc.returncode or "warning:" in log:
                raise RuntimeError(log)
        elif not proc.returncode or log.strip() != "uncaught exception: " + err:
            raise RuntimeError(f"expected {err!r}, got {proc.returncode}: {log}")
        return proc.returncode

    packages = a.scope.resolve()
    source = package / "sources"
    originals = packages / "guarded-slot-activation/sources"
    sequence = [
        source/"DirectSlotPrefix.lean", source/"DirectSlotSection.lean", originals/"DirectSlotMeaning.lean",
        source/"DirectSlotEffect.lean", originals/"DirectSlotProjection.lean",
        packages/"guarded-slot-witness/DirectSlotWitness.lean", source/"PoolSlot.lean", source/"PoolSlotDomain.lean",
        source/"PoolSlotEffect.lean", source/"PoolSlotMain.lean"]
    if not a.prebuilt:
        for f in sequence:
            lean("-R", f.parent, "-o", stage/(f.stem+".olean"), f)
        joint = temporary/"Joint.lean"
        joint.write_text("import PoolSlotEffect\nimport DirectSlotProjection\n")
        lean(joint)
    original = a.bluetooth.resolve()
    raw = original.read_bytes()
    start, va, entries, sh, pool, length = elf_fields(raw)
    slot = start+16*len(entries)
    expected_source = "3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124"
    assert sha(raw) == expected_source
    assert not any(tag in [15,29] for tag, _ in entries)
    report = []
    def invoke(label, path, mode, text, err=None, index=None):
        before = path.read_bytes()
        output = temporary/(label+".elf")
        code = lean("--run", source/"PoolSlotMain.lean", path, output, mode, text, err=err)
        row = {"case":label,"source":sha(before),"mode":mode,"text_utf8_hex":text.encode().hex(),"exit":code}
        if err:
            assert not output.exists()
            row["error"] = err
        else:
            tag = {"runpath":29,"rpath":15}[mode]
            assert before[pool+index:pool+index+len(text)+1] == text.encode()+b"\0"
            expected = bytearray(before)
            struct.pack_into("<QQ", expected, slot, tag, index)
            actual = output.read_bytes()
            assert actual == expected
            row.update(index=index,target=sha(actual),size=len(actual),changed=[i for i,(a,b) in enumerate(zip(before,actual)) if a!=b])
        assert path.read_bytes() == before
        report.append(row)
    def changed(label, changes):
        content = bytearray(raw)
        for pos, b in changes:
            content[pos:pos+len(b)] = b
        path = temporary/(label+".input")
        path.write_bytes(content)
        return path

    invoke("complete",original,"runpath","$ORIGIN/../lib",index=2646)
    invoke("interior",original,"rpath","/lib",index=2656)
    absent = "requested path is absent from the selected dynamic string pool"
    for label,path in [("bluetooth",original),("true",a.true.resolve()),("ls",a.ls.resolve())]:
        invoke(label+"-absent",path,"runpath","$ORIGIN/lib",err=absent)
    invoke("invalid-old-residual",changed("invalid-old-residual",[(slot+8,b"\xff"*8)]),"runpath","$ORIGIN/../lib",index=2646)
    invoke("duplicate",changed("duplicate",[(pool+2646,b"/lib\0/lib\0")]),"runpath","/lib",index=2646)
    got = next(i for i,(tag,_) in enumerate(entries) if tag==3)
    alias=changed("value-alias",[(start+got*16+8,struct.pack("<Q",va+16*len(entries)+8))])
    invoke("value-alias",alias,"runpath","/lib",err="candidate row overlaps an elected source observation")
    narrow = changed("narrow",[(sh+32,struct.pack("<Q",(len(entries)+1)*16))])
    invoke("narrow-section",narrow,"runpath","/lib",err="insufficient SHT_DYNAMIC capacity")
    (temporary/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    print(temporary)


if __name__ == "__main__":
    main()
