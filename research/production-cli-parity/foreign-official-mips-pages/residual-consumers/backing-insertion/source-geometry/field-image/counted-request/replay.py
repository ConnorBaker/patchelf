"""Compare counted RPATH operands with the linked and direct runtime interpretations."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
upstream = "2b4b49d36b62690860414dd127f567be4f1f3208"
native = "418aeaf9ab808ed5f023efe0d85787b339d065ac6450b95ef369c18c7f3c9def"
parser = argparse.ArgumentParser()
parser.add_argument("archive", type=Path, help="zstd-compressed selected Lean executable")
args = parser.parse_args()

def blob(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def observations(b, size):
    assert b[:6] == b"\x7fELF\x01\x01"
    phoff, shoff = struct.unpack_from("<II", b, 28)
    psize, nph, ssize, nsh, names = struct.unpack_from("<5H", b, 42)
    ph = [struct.unpack_from("<8I", b, phoff + i * psize) for i in range(nph)]
    sh = [struct.unpack_from("<10I", b, shoff + i * ssize) for i in range(nsh)]
    strings = sh[names][4]
    [dynamic] = [s for s in sh if b[strings+s[0]:].split(b"\0", 1)[0] == b".dynamic"]
    linked_pool = sh[dynamic[6]]
    [rt] = [p for p in ph if p[0] == 2]

    def rows(pos, length):
        active = []
        for row in struct.iter_unpack("<II", b[pos:pos+length]):
            if row[0] == 0:
                return active
            active.append(row)
        raise ValueError("missing terminator")

    def names_at(entries, pos):
        [(mode, index)] = [(k, i) for k, i in entries if k in (15, 29)]
        raw = b[pos+index:pos+index+size+1]
        return mode, raw, [(k, b[pos+i:].split(b"\0", 1)[0]) for k,i in entries if k == 1]

    direct = rows(rt[1], rt[4])
    [va] = [v for k,v in direct if k == 5]
    [length] = [v for k,v in direct if k == 10]
    [base] = [p[1]+va-p[2] for p in ph if p[0] == 1 and p[2] <= va and va+length <= p[2]+p[4]]
    linked = names_at(rows(dynamic[4],dynamic[5]), linked_pool[4])
    assert linked == names_at(direct,base)
    return linked

occupied = gzip.decompress(blob("73ea49ca", "research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"))
assert digest(occupied) == "3198294b42d846bf7e7d06896ac9f39b917acfed656c6b0ec25ab65d11fdd29a"
report = []
with tempfile.TemporaryDirectory(prefix="patchelf-counted-growth-") as tmp:
    stage = Path(tmp)
    cpp = stage / "cpp"
    for name in ["patchelf.cc","patchelf.h","elf.h"]:
        (stage / name).write_bytes(blob(upstream, "src/" + name))
    subprocess.run(["c++","-std=c++17","-O0",stage / "patchelf.cc","-o",cpp],check=True)
    lean = stage / "lean"
    with lean.open("wb") as dest:
        subprocess.run(["zstd","-dcq",args.archive],stdout=dest,check=True)
    lean.chmod(0o700)
    assert digest(lean.read_bytes()) == native
    for placement in [0,1]:
        source = stage / "source"
        original = occupied[:2008] + bytes([placement]) + occupied[2009:]
        source.write_bytes(original)
        _,_,before = observations(original,12)
        for impl in [cpp,lean]:
            for suffix in [b"X",b"Y"]:
                requested = b"$ORIGIN/libs\0" + suffix
                operand, out = stage / "operand", stage / "out"
                operand.write_bytes(requested)
                out.unlink(missing_ok=True)
                run = subprocess.run([impl,"--force-rpath","--set-rpath","@"+str(operand),"--output",out,source],capture_output=True)
                rec = {"occupied":bool(placement),"implementation":impl.name,"operand_hex":requested.hex(),"status":run.returncode}
                assert source.read_bytes() == original
                if run.returncode:
                    rec.update(error=run.stderr.decode().strip(),published=out.exists())
                else:
                    b = out.read_bytes()
                    mode, raw, after = observations(b,len(requested))
                    assert after == before and mode == 15
                    printed = subprocess.check_output([impl,"--print-rpath",out])
                    assert raw == requested + b"\0" and printed == requested.split(b"\0", 1)[0] + b"\n"
                    rec.update(size=len(b),sha256=digest(b),storage=raw.hex(),printed=printed.hex())
                report.append(rec)
expected = json.loads((here / "results.json").read_text())
assert report == expected
print(f"Verified {len(report)} forced SETs with counted requests, linked and runtime reads, and public queries")
