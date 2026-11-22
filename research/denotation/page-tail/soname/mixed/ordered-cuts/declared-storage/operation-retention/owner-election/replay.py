"""Run a bound c623 VM against the two-line owner election in a temporary prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
MIXED = HERE.parents[3]
BASE = "c623bb2f50e5ba82911df922b152750afa3a4fb1"
SHA = "499b32a9f0465195c0bbcb23202108dea9d49a523e00c5c11773444d72970682"
flags = Path("Patchelf/CLI/Flags.lean")
sys.dont_write_bytecode = True
tools = runpy.run_path(str(HERE.parent / "replay.py"))
widths = {159: 1, 160: 1, 176: 17, 239: 1}
parser = argparse.ArgumentParser(description=__doc__)
for key in ("repo", "c623", "sdk"):
    parser.add_argument("--" + key, type=Path, required=True)
args = parser.parse_args()
sdk = args.sdk.resolve()
original = args.c623.resolve()
digest = lambda b: hashlib.sha256(b).hexdigest()

def git(path):
    return subprocess.check_output(["git", "-C", args.repo, "show", BASE + ":" + path])

def rows(binary):
    ph, sh = struct.unpack_from("<QQ", binary, 32)
    ps, pn, ss, sn = struct.unpack_from("<4H", binary, 54)
    sections = [struct.unpack_from("<IIQQQQIIQQ", binary, sh+i*ss) for i in range(sn)]
    programs = [struct.unpack_from("<IIQQQQQQ", binary, ph+i*ps) for i in range(pn)]
    section, = [s for s in sections if s[1] == 6]
    program, = [p for p in programs if p[0] == 2]
    def entries(at, size):
        result = []
        for off in range(at, at+size-15, 16):
            tag, index = struct.unpack_from("<QQ", binary, off)
            if tag == 0:
                break
            result.append((tag, index))
        return result
    return section[5], {"sectionRows":entries(*section[4:6]), "programRows":entries(program[2], program[5])}

def inputs(cases):
    with tarfile.open(MIXED / "fixtures.tar.gz") as archive:
        for name in ("base", "named-dead", "duplicate", "needed-alias", "deps/libzzroledep.so"):
            path = (cases.parent if "/" in name else cases) / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(archive.extractfile(name).read())
    for start, width in widths.items():
        b = bytearray((cases / "base").read_bytes())
        b[268] = 17
        struct.pack_into("<HQQ", b, 270, 8, 0x400198 + start, width)
        for j in range(max(start, 160), min(240, start + width)):
            b[0x198+j] = (j % 31) + 128
        (cases / str(start)).write_bytes(b)
    b = bytearray((cases / "160").read_bytes())
    struct.pack_into("<QQ", b, 0x198+16, 14, struct.unpack_from("<Q", b, 0x198+40)[0])
    (cases / "duplicate-tail").write_bytes(b)

expected = json.loads(gzip.decompress((HERE / "results.json.gz").read_bytes()))
with tempfile.TemporaryDirectory(prefix="soname-owner-") as tmp:
    w = Path(tmp)
    alt = w / "joined"
    cases = w / "bin"
    cases.mkdir()
    (w / "lib").mkdir()
    inputs(cases)
    subprocess.run(["cc", "-shared", "-fPIC", "-nostdlib", "-Wl,--build-id=none", "-x", "c", "-", "-o", w/"lib/long-directory-name"],
                   input=b"int package_observation = 917;", check=True)
    for folder in ("Cli", "Patchelf"):
        for p in (original / folder).rglob("*"):
            if p.is_file() and not (p.parent == original / flags.parent and p.name.startswith("Flags.")):
                dst = alt / p.relative_to(original)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.symlink_to(p.resolve())
    (w / "version").write_bytes(git("version"))
    src = git("lean/" + str(flags))
    # Some flat compiler captures keep the edited source separately from the interfaces.
    (alt / flags).write_bytes(src)
    subprocess.run(["patch", str(alt/flags), str(HERE/"owner.patch")], check=True)
    assert digest((alt / flags).read_bytes()) == SHA
    subprocess.run([sdk/"lean", "-DwarningAsError=true", "-o", flags.with_suffix(".olean"), flags],
                   cwd=alt, check=True, env=os.environ | {"LEAN_PATH":str(alt)})
    for label, name, op, record in expected:
        env = os.environ | {"LEAN_PATH":str(original if label == "c623" else alt), "LD_LIBRARY_PATH":str(w / "deps")}
        source = cases / name
        dest = cases / "out"
        before = source.read_bytes()
        dest.write_bytes(b"sentinel")
        dest.chmod(0o755)
        call = subprocess.run([sdk/"lean", "--run", MIXED/"Run.lean", op, tools["requested"], "--output", dest, source],
                              capture_output=True, text=True, env=env, timeout=30)
        seen = dict(code=call.returncode, stderr=call.stderr.strip(), source=digest(before))
        assert not call.stdout and source.read_bytes() == before
        if call.returncode:
            assert dest.read_bytes() == b"sentinel"
        else:
            output = dest.read_bytes()
            size, selected = rows(output)
            seen.update(output=digest(output), size=size, names=tools["reads"](output, selected))
            if name.isdigit() or name == "duplicate-tail":
                width = 1 if name == "duplicate-tail" else widths[int(name)]
                observed = tools["widths"]["table"](output)
                seen["declared"] = observed["declared"] if observed["fits"] else None
                seen["exec"] = subprocess.run([dest], capture_output=True, env=env, timeout=10).returncode
                dl = subprocess.run([sys.executable, "-IS", "-c", tools["probe"], dest, str(width)],
                                    capture_output=True, text=True, env=env, timeout=10)
                seen["dl"] = [dl.returncode, dl.stdout.splitlines()]
        assert record == seen, (label, name, op, record, seen)
print("PASS 34 ordinary commands including all four new SONAME successes, 13 prior byte-identical outputs")
