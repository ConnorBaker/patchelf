"""Exercise the public staged qualifier and the compiled ordinary command on fresh native fixtures."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for field in ("lean", "product", "imports", "runner", "output"):
    p.add_argument("--" + field, type=Path, required=True)
a = p.parse_args()
lean, product, imports, runner, out = (path.resolve() for path in vars(a).values())
out.mkdir(parents=True, exist_ok=False)
base = product / "lean/.lake"
writer = base / "build/bin/patchelf"
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [imports, base / "build/lib/lean", base / "packages/Cli/.lake/build/lib/lean"])))

def run(args, cwd=out, extra=None, check=True, source=None):
    return subprocess.run(args, cwd=cwd, env=env | (extra or {}), capture_output=True,
                          check=check, text=True, input=source, timeout=90)

def digest(b):
    return hashlib.sha256(b).hexdigest()

reader = (here.parent / "production-needed-public/hidden_note.py").read_bytes()
ns = {"struct": struct, "sha": digest}
node, = [n for n in ast.parse(reader).body if getattr(n, "name", "") == "runtime_notes"]
exec(compile(ast.Module([node], []), "registered runtime note reader", "exec"), ns)
notes = ns["runtime_notes"]
rows = {}
for versioned in (True, False):
    d = out / ("versioned" if versioned else "unversioned")
    before, after = d / "before", d / "after"
    before.mkdir(parents=True); after.mkdir()
    for sym, value in [("alpha", 37), ("beta", 5)]:
        lib = "lib" + sym + ".so"
        flags = ["cc", "-nostdlib", "-fPIC", "-shared", "-Wl,--build-id=none,-soname," + lib]
        if versioned:
            script = d / (sym + ".map")
            script.write_text(f"V_{sym} {{ global: {sym}; local: *; }};\n")
            flags.append("-Wl,--version-script=" + str(script))
        run([*flags, "-x", "c", "-", "-o", before/lib], d, source=f"int {sym}(void){{return {value};}}\n")
        shutil.copy(before/lib, after/("alpha.so" if sym == "alpha" else lib))
    (d/"main.c").write_text("extern int alpha(void),beta(void);int main(void){return (alpha()+beta()==42)?0:1;}\n")
    run(["cc", "-Wl,--build-id=none,--section-start,.interp=0x1000", "-Wl,-rpath,$ORIGIN",
         "main.c", "-L"+str(before), "-lalpha", "-lbeta", "-o", "source"], d)
    run([writer, "--build-resolution-cache", "--output", "note", "source"], d)
    run(["strip", "--strip-debug", "-o", "cached", "note"], d)
    cached = (d/"cached").read_bytes()
    for hidden in (False, True):
        w = d/("hidden" if hidden else "canonical"); w.mkdir()
        src = cached.replace(b".note.nixos.ldcache\0", b".note.nixos.hidden0\0") if hidden else cached
        assert src.count(b".note.nixos.ldcache\0") == int(not hidden) and len(notes(src)) == 1
        input_file = w/"input.elf"; input_file.write_bytes(src); input_file.chmod(0o755)
        (w/"old").write_bytes(b"libalpha.so"); (w/"new").write_bytes(b"alpha.so")
        target = w/"certified"; target.write_bytes(b"preexisting destination")
        native_before = dict(LD_LIBRARY_PATH=str(before), LD_BIND_NOW="1")
        native_after = dict(LD_LIBRARY_PATH=str(after), LD_BIND_NOW="1")
        run([input_file], w, native_before)
        result = run([lean, runner], w, dict(NEEDED_INPUT="input.elf", NEEDED_OLD="old",
                     NEEDED_NEW="new", NEEDED_OUTPUT="certified"), check=False)
        run([writer, "--replace-needed", "libalpha.so", "alpha.so", "--output", "actual", "input.elf"], w)
        actual = (w/"actual").read_bytes()
        run([w/"actual"], w, native_after)
        row = dict(source=digest(src), actual=digest(actual), originalNotes=notes(src), actualNotes=notes(actual),
                   beforeExit=0, actualExit=0, stagedExit=result.returncode)
        if versioned:
            assert result.returncode == 0 and target.read_bytes() == actual and not notes(actual), result.stdout + result.stderr
            r = run([lean, here/"StagesProbe.lean"], w)
            mid = w/"intermediate"; mid.chmod(0o755); target.chmod(0o755)
            run([mid], w, native_before); run([target], w, native_after)
            assert not notes(mid.read_bytes())
            assert "File: libalpha.so" in run(["readelf", "--version-info", mid], w).stdout
            assert "File: alpha.so" in run(["readelf", "--version-info", target], w).stdout
            row.update(intermediate=digest(mid.read_bytes()), intermediateExit=0, certifiedExit=0,
                       stages=r.stdout.strip(), bytesEqual=True)
        else:
            assert result.returncode != 0 and "request keeps the cache" in result.stdout + result.stderr
            assert target.read_bytes() == b"preexisting destination" and notes(actual) == notes(src)
            row.update(stagedDiagnostic="request keeps the cache", sentinel=True)
        assert src == input_file.read_bytes()
        rows[d.name+"/"+w.name] = row
# An independent PHT role shares one byte of the cache record.
w = out/"versioned/canonical"
src = bytearray((w/"input.elf").read_bytes())
ph = struct.unpack_from("<Q", src, 32)[0]
stride, n = struct.unpack_from("<HH", src, 54)
phdrs = [struct.unpack_from("<II6Q", src, ph+i*stride) for i in range(n)]
other = next(i for i, r in enumerate(phdrs) if r[0] == 0x6474e550)
note, = notes(src)
_, _, off, va, pa, _, _, _ = next(r for r in phdrs if r[0] == 4 and r[2] == note["offset"])
struct.pack_into("<5Q", src, ph+other*stride+8, off, va, pa, 1, 1)
(w/"alias.elf").write_bytes(src)
why = "cache invalidation requires a single separately owned runtime note"
row = {}
for label, cmd, extra in [
    ("staged", [lean, runner], dict(NEEDED_INPUT="alias.elf", NEEDED_OLD="old", NEEDED_NEW="new", NEEDED_OUTPUT="alias-staged")),
    ("actual", [writer, "--replace-needed", "libalpha.so", "alpha.so", "--output", "alias-actual", "alias.elf"], {}),
]:
    path = w/("alias-"+label); path.write_bytes(b"preexisting destination")
    r = run(cmd, w, extra, check=False)
    assert r.returncode and why in r.stdout+r.stderr and path.read_bytes() == b"preexisting destination"
    row[label] = dict(exit=r.returncode, diagnostic=why, sentinel=True)
rows["versioned/shared-note-byte"] = dict(source=digest(src), originalNotes=notes(src), **row)
(out/"receipt.json").write_text(json.dumps(dict(writer=digest(writer.read_bytes()), runner=digest(runner.read_bytes()),
    reader=digest(reader), cases=rows), indent=2)+"\n")
