"""Run with Lean 4.29.1, product 15113183 LEAN_PATH and the pinned reference executable."""
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RUN = next(p for p in HERE.parents if p.name == "mixed") / "Run.lean"
SENTINEL = b"keep destination"
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def run(args, **kw):
    return subprocess.run(args, capture_output=True, text=True, timeout=kw.pop("timeout",60), **kw)

def resident(filename, name):
    obj = ctypes.CDLL(filename)
    try:
        found = ctypes.CDLL(name, mode=os.RTLD_NOLOAD | os.RTLD_NOW)
    except OSError:
        return False
    def addr(handle):
        return ctypes.addressof(ctypes.c_ubyte.in_dll(handle, "sampled"))
    try:
        return addr(obj) == addr(found)
    except ValueError:
        return False

def observe(file, name):
    file.chmod(0o755)
    result = run(["readelf", "-d", file], check=True)
    refs = re.findall(r"\((SONAME|RPATH|RUNPATH)\).*?\[(.*?)\]", result.stdout)
    identity = run([sys.executable, "-B", __file__, "resident", str(file), name], check=True)
    return dict(sha256=digest(file), size=file.stat().st_size, names=refs, kernel=run([file]).returncode,
                resident=identity.stdout.strip()=="True")

def replay(w, editor):
    assert digest(editor) == UPSTREAM
    runpy.run_path(str(HERE.parent / "inputs.py"))["make"](w)
    selected = ["lean", "--run", RUN]
    proof = ["lean", "--run", HERE / "Check.lean"]
    repo = run(["git", "-C", HERE, "rev-parse", "--show-toplevel"], check=True).stdout.strip()
    parent = Path(os.environ["LEAN_PATH"]).resolve()
    donor = json.loads(gzip.decompress((HERE / "parent-vm.json.gz").read_bytes()))
    assert donor["source"] == "15113183d0e1407909d782276815249138fb1c73"
    for module, artifacts in donor["facets"].items():
        for ext, sha in artifacts.items():
            assert digest(parent / (module.replace(".","/")+ext)) == sha
    overlay = w / "overlay"
    shutil.copytree(parent, overlay, copy_function=os.link)
    module = Path("Patchelf/CLI/Flags")
    # The shared parent is immutable. Remove only this copy's hardlink names.
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".lean"]:
        (overlay / module.with_suffix(suffix)).unlink(missing_ok=True)
    stage = w / "source"
    source = stage / "lean" / module.with_suffix(".lean")
    source.parent.mkdir(parents=True)
    source.write_bytes(subprocess.check_output(["git", "-C", repo, "show", "15113183:lean/Patchelf/CLI/Flags.lean"]))
    (stage / "version").write_bytes(subprocess.check_output(["git", "-C", repo, "show", "15113183:version"]))
    run(["git", "apply", HERE/"selection.patch"], cwd=stage, check=True)
    assert digest(source) == "8165238451d97d3363930e1b7af94ebc3c06f5d73e4c0c66647c3285444ba506"
    run(["lean", "-DwarningAsError=true", "-o", overlay/module.with_suffix(".olean"),
         module.with_suffix(".lean")], cwd=stage/"lean", check=True)
    extra_env = dict(os.environ, LEAN_PATH=str(overlay))
    overlap = w / "Overlap.lean"
    shutil.copyfile(HERE/"Overlap.lean",overlap)
    run(["lean","-DwarningAsError=true","-o","Overlap.olean","Overlap.lean"],cwd=w,check=True)
    run(["leanchecker","--fresh","Overlap"],cwd=w,timeout=180,env=dict(os.environ,LEAN_PATH=str(w)+":"+str(parent)),check=True)
    out = w / "result"
    records = {}
    def call(label, cmd, name="x", env=None):
        out.write_bytes(SENTINEL)
        p = run(cmd,env=env)
        rec = dict(status=p.returncode, stdout=p.stdout, stderr=p.stderr)
        if p.returncode:
            assert out.read_bytes() == SENTINEL
        else:
            rec["image"] = observe(out, name)
        records[label] = rec
        return rec
    for original, current in [("watched",16), ("soname-src",31)]:
        src = w / original
        assert struct.unpack_from("<Q", src.read_bytes(),416)[0] == current
        records[original] = observe(src, "x")
        for text in ["x", "sampled"]:
            args = ["--set-soname", text, "--output", out, src]
            for k,prefix in [("ordinary", selected), ("upstream",[editor])]:
                r = call(f"{original}/{k}/{text}", prefix + args, text)
                if k == "ordinary" and text == "x":
                    assert r["status"] == 1 and "initial object data changed" in r["stderr"]
                else:
                    assert r["status"] == 0 and r["image"]["resident"]
                    assert r["image"]["names"] == [("SONAME",text),("RPATH","/original/long")]
                    assert r["image"]["kernel"] == (1 if k == "upstream" else 0)
        data = bytearray(src.read_bytes())
        data[312+current:314+current] = b"x\0"
        fixed = w / "fixed"
        fixed.write_bytes(data)
        records[original+"/fixed"] = observe(fixed, "x")
        checked = run(proof + [src, fixed, "x"])
        records[original+"/checked_fixed"] = [checked.returncode, checked.stdout, checked.stderr]
        assert "11 roles: [some 16]" in checked.stdout
        assert checked.returncode == (1 if current == 31 else 0)
        branch = call(original+"/choice", selected + ["--print-soname","--set-soname","x","--output",out,src],
                      env=extra_env)
        assert branch["stdout"].strip() == ("libsample.so" if current == 16 else "riginal/long")
        assert branch["status"] == 0 and branch["image"]["resident"] and branch["image"]["kernel"] == 0
        assert branch["image"]["sha256"] == "5ed37179f1f1fc2fc65156b189805b6951dd4f2d49962497b0e82286d48cfb59"
        run(selected + ["validate", out], check=True)
        run(proof + [src,out,"x"], check=True)
        prior = call(original+"/choice/stored", selected + ["--set-soname","sampled","--output",out,src],
                     "sampled",extra_env)
        assert prior == records[original+"/ordinary/sampled"]
    # One field changes which equal spelling dlsym actually needs.
    for owner in [8,16]:
        src = w / f"duplicate-{owner}"
        data = bytearray((w/"watched").read_bytes())
        data[328:336] = b"sampled\0"
        struct.pack_into("<I",data,0xf0+48,owner)
        src.write_bytes(data)
        source = observe(src,"sampled")
        assert source["resident"] and source["names"][0] == ("SONAME","sampled")
        records[src.name] = source
        for slot in sorted({16, 24-owner}):
            b = bytearray(data)
            b[312+slot:320+slot] = b"1234567\0"
            struct.pack_into("<Q",b,416,slot)
            fixed = w/"duplicate-proposal"
            fixed.write_bytes(b)
            check = run(proof+[src,fixed,"1234567"])
            assert "11 roles: [none]" in check.stdout
            assert check.returncode == (1 if owner == slot else 0)
            image = observe(fixed,"1234567")
            assert image["resident"] == (slot != owner)
            assert image["kernel"] == 0
            records[f"{src.name}/slot-{slot}"] = dict(image=image,status=check.returncode,stdout=check.stdout)
        entry = ["--set-soname","1234567","--output",out,src]
        old = call(src.name+"/normal",selected+entry)
        new = call(src.name+"/candidate",selected+entry,env=extra_env)
        assert old == new and old["status"] == 1
    src = w / "absent"
    data = bytearray((w/"watched").read_bytes())
    records_begin = 408
    rows = [data[i:i+16] for i in range(records_begin,records_begin+160,16)]
    data[records_begin:records_begin+160] = b"".join(r for r in rows if int.from_bytes(r[:8],"little") not in (14,15)) + bytes(32)
    src.write_bytes(data)
    for flag in ["--set-soname","--set-rpath"]:
        for k,prefix in [("ordinary",selected),("upstream",[editor])]:
            # Empty SONAME is a row observation. Never call dlopen("") as its oracle.
            rec = call(f"absent/{k}/{flag}",prefix+[flag,"","--output",out,src])
            if flag == "--set-rpath":
                assert rec["status"] == 0 and rec["image"]["names"] == []
            elif k == "upstream":
                assert rec["image"]["names"] == [("SONAME","")]
            else:
                assert rec["status"] == 1
    for flag in ["--set-soname","--set-rpath"]:
        rec = call(f"absent/candidate/{flag}",selected+[flag,"","--output",out,src],env=extra_env)
        assert rec == records[f"absent/ordinary/{flag}"]
    return records

if __name__ == "__main__":
    if sys.argv[1] == "resident":
        print(resident(sys.argv[2], sys.argv[3]))
    else:
        with tempfile.TemporaryDirectory(prefix="soname-slot-") as scratch:
            print(json.dumps(replay(Path(scratch),Path(sys.argv[1]).resolve()), indent=2))
