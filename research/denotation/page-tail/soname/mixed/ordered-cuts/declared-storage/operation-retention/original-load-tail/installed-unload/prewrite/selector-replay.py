"""Replay selected optional layout experiments over one authenticated 7558 flat prefix."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
prior = runpy.run_path(str(here / "replay.py"))
receipt = json.loads(gzip.decompress((here / "selector-results.json.gz").read_bytes()))
revision = "7558cd19ac1d9c07e70bc164912b93579b90c236"
parser = argparse.ArgumentParser(description=__doc__)
for key in ("sdk", "repo", "prefix", "libz"):
    parser.add_argument("--" + key, type=Path, required=True)
parser.add_argument("--variant", choices=["baseline", "trial", "sparse", "post"], action="append")
args = parser.parse_args()
sdk, repo, prefix, libz = (s.resolve() for s in (args.sdk, args.repo, args.prefix, args.libz))
hashbytes = lambda b: hashlib.sha256(b).hexdigest()

def git(file):
    return sp.check_output(["git", "-C", repo, "show", revision+":"+str(file)])

def compile_module(folder, env, name):
    file = Path(*name.split("."))
    sp.run([sdk/"lean", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), file.with_suffix(".lean")],
           cwd=folder, env=env, check=True)

def fixtures(w):
    images = dict(prior["originals"](libz.read_bytes()))
    images["libz.so.1.3.src"] = images.pop("stock")
    records = json.load(gzip.open(here.parents[1]/"gnu-bytes.json.gz"))
    for key in ("huge", "orig96", "orig160"):
        images[key] = base64.b64decode(records[receipt["inputs"][key]])
    with tarfile.open(here.parents[5]/"fixtures.tar.gz") as archive:
        for key in ("duplicate", "base", "named-dead", "needed-alias"):
            images[key] = archive.extractfile(key).read()
    src = images["gap-zero"]
    at, = struct.unpack_from("<Q", src, 32)
    width, count = struct.unpack_from("<HH", src, 54)
    for i in range(count):
        off = at + i*width
        row = struct.unpack_from("<II6Q", src, off)
        if row[0] == 1 and row[5] < row[6]:
            for length in (128, 256, 257):
                b = bytearray(src)
                struct.pack_into("<Q", b, off+40, row[5]+length)
                images["cap"+str(length)] = bytes(b)
    assert {k:hashbytes(b) for k,b in images.items()} == receipt["inputs"]
    target = w / "bin"
    target.mkdir()
    for k,b in images.items():
        (target/k).write_bytes(b)

def build(w, variant):
    env = os.environ | {"PATH":str(sdk) + ":" + os.environ["PATH"]}
    if variant == "baseline":
        return env | {"LEAN_PATH":str(prefix)}
    out = w/variant/"lean"
    affected = receipt["reverse"] if variant=="sparse" else ["Patchelf.CLI.Flags", "Patchelf.Main"]
    for path in prefix.rglob("*"):
        if not path.is_file():
            continue
        rel = path.relative_to(prefix)
        if any(rel.as_posix().startswith(m.replace(".", "/") + ".") for m in affected):
            continue
        dest = out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.symlink_to(path.resolve())
    for m in affected:
        rel = Path(*m.split(".")).with_suffix(".lean")
        (out/rel).parent.mkdir(parents=True, exist_ok=True)
        (out/rel).write_bytes(git(Path("lean")/rel))
    (out.parent/"version").write_bytes(git("version"))
    sp.run(["patch", "-p1", "-i", here/("selector-"+variant+".patch")], cwd=out.parent, check=True)
    assert hashbytes((out/"Patchelf/CLI/Flags.lean").read_bytes()) == receipt["source"][variant]
    env["LEAN_PATH"] = str(out)
    for m in affected:
        compile_module(out, env, m)
    if variant == "sparse":
        flag = (out/"Patchelf/CLI/Flags.lean").read_text()
        start = flag.index("def rawConflict ")
        end = flag.index("open ClassView in\ndef choosePool", start)
        func = flag[start:end].replace("def rawConflict (src : ByteArray) (s : PathNameSource)",
                    "def rawConflictOn (demand : Except String InitialLoadTail.Demand)").replace(
                    "in ← InitialLoadTail.acquire s.view src", "in ← demand")
        (w/"ConflictOn.lean").write_text("import Patchelf.CLI.Flags\nopen Patchelf Elf CLI ClassView\n"+func+(here/"SelectorInjected.fragment").read_text())
        old = git("lean/Patchelf/Elf/PoolGrowth.lean").decode()
        pg = old[old.index("def encodeWithTable "):old.index("end Patchelf.Elf",old.index("def encodeWithTable "))]
        pg = pg.replace("encodeWithTable", "originalTable").replace("encodeEditWith","originalEdit")
        (w/"PoolEq.lean").write_text("import Patchelf.Elf.PoolGrowth\nnamespace Patchelf.Elf\n"+pg+
            "theorem unchangedTable : @encodeWithTable = @originalTable := rfl\ntheorem unchangedEdit : @encodeEditWith = @originalEdit := rfl\nend Patchelf.Elf\n")
        proofenv = env | {"LEAN_PATH":str(w)+":"+str(out)}
        for name in ("PoolEq", "ConflictOn"):
            compile_module(w, proofenv, name)
            sp.run([sdk/"leanchecker",name],env=proofenv,cwd=w,check=True)
        for name,command in (("injected",[w/"ConflictOn.lean","bin/libz.so.1.3.src"]),
                 ("diagnosis",[here/"SelectorCases.lean",*("bin/"+x for x in ["libz.so.1.3.src","gap-odd","gap-zero","needed-alias","cap257","huge"])])):
            observed = sp.check_output([sdk/"lean","--run",*command],cwd=w,env=proofenv,text=True).strip().splitlines()
            assert observed == receipt[name], observed
    return env

prior["bindings"](prefix)
with tempfile.TemporaryDirectory(prefix="typed-pool-selector-") as tmp:
    w = Path(tmp)
    fixtures(w)
    sp.run(["cc","-O2",here/"SelectorClient.c","-ldl","-o",w/"by-name"],check=True)
    sp.run(["cc","-O2",here.parent/"unload.c","-ldl","-o",w/"unload"],check=True)
    (w/"link.c").write_text("extern const char* zlibVersion(void); const char* check_version(void){return zlibVersion();}\n")
    (w/"MainOnly.lean").write_text("import Patchelf.Main\n")
    for variant in args.variant or ["baseline", "trial", "sparse", "post"]:
        env = build(w, variant)
        for name, actions in receipt["normalCommands"].items():
            source = w/"bin"/name
            before = source.read_bytes()
            for action, results in actions.items():
                if variant not in results:
                    continue
                out = w/"out"
                out.write_bytes(b"sentinel")
                proc = sp.run([sdk/"lean","--run",w/"MainOnly.lean","--"+action,
                    "$ORIGIN/../lib/long-directory-name","--output",out,source],env=env,capture_output=True,text=True,timeout=60)
                assert [proc.returncode,proc.stderr.strip(),hashbytes(out.read_bytes())] == results[variant], (variant, name, action)
                assert not proc.stdout and source.read_bytes()==before
                if name=="libz.so.1.3.src" and action=="set-soname" and proc.returncode==0:
                    assert prior["debuglink"](before)==prior["debuglink"](out.read_bytes())
                    assert sp.check_output([w/"unload",out],text=True).strip()=="1.3 cbf43926 0000000000000000 1"
                    assert sp.check_output([w/"by-name",out,receipt["request"]],text=True).strip()=="same linked object = 1"
                    sp.run(["cc","-fPIC","-shared","-nostdlib","-Wl,--no-as-needed",w/"link.c",out,"-o",w/"consumer.so"],check=True)
                    metadata=sp.check_output(["readelf","-dW",w/"consumer.so"],text=True)
                    assert "Shared library: ["+receipt["request"]+"]" in metadata
        print("PASS", variant, flush=True)
