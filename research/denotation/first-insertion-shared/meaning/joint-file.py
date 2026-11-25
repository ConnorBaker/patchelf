"""Rebuild the ordinary paired writer, check its joint file law, compare the predicted writes."""
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
arrays = runpy.run_path(str(HERE / "array-rows.py"))
h, moved, cost = (arrays[key] for key in ("h", "moved", "cost"))
old = json.loads((HERE / "array-rows.json").read_bytes())
CHECK = """import JointFile
open Editor.Header
#eval show IO Unit from do
  let env (key : String) : IO String := do
    let some v ← IO.getEnv key | throw (IO.userError key)
    return v
  let file ← env "SOURCE"
  let some e := JointFile.qualify (← IO.FS.readBinFile file) file (← env "SPELLING")
    | IO.println "unqualified"; return
  IO.FS.writeBinFile (← env "MIDFILE") (emit e.pathPlan.1 e.pathPlan.2.1)
  IO.FS.writeBinFile (← env "FINALFILE") (emit e.flagPlan.1 e.flagPlan.2.1)
  IO.println s!"{e.pathPlan.2.1.length} {e.flagPlan.2.1.length} {e.before.length} {e.after.length} {e.debugger}"
"""


def build(work):
    builddir = work / "build"
    builddir.mkdir()
    exe = h["build"](builddir, True)
    editor = builddir / "editor"
    sdk = h["s"]["h"]["SDK"]
    env = os.environ | {"PATH": str(sdk) + ":" + os.environ["PATH"]}
    for name in ["array-rows.patch", "joint-file.patch"]:
        subprocess.run(["patch", "-s", "-p1", "-i", HERE / name], cwd=editor, check=True)
    subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=env, check=True, stdout=sys.stderr)
    subprocess.run([sys.executable, "-B", HERE / "audit.py", editor], env=env, check=True, stdout=sys.stderr)
    return editor, exe, env


def check(work, editor, exe, env):
    for module in ["JointWords", "JointFile"]:
        shutil.copyfile(HERE / (module + ".lean"), editor / (module + ".lean"))
    (editor / "JointFileProbe.lean").write_text(CHECK)
    paths = [editor / ".lake/build/lib/lean", editor,
             editor / "proofs/.lake/build/lib/lean", editor / "proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    env = env | {"LEAN_PATH": os.pathsep.join(map(str, paths))}
    for module in ["JointWords", "JointFile"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                       cwd=editor, env=env, check=True)
    subprocess.run(["leanchecker", "--fresh", "JointFile"], cwd=editor, env=env, check=True)
    fixtures = work / "fixtures"
    if not fixtures.exists():
        fixtures.mkdir()
        h["prepare"](fixtures)
        h["mutate"](fixtures)
        shutil.copytree(fixtures / "installed", work / "relocated")
        (work / "relocated/bin").mkdir()
        (work / "prefix").symlink_to(work / "relocated")
    for name in ["compress-client.c", "vexe.map"]:
        shutil.copyfile(fixtures / name, work / name)
    debug = runpy.run_path(str(HERE / "linked-pages.py"))["compiled_debug_source"](work)[0]
    mid, final = work / "predicted-mid", work / "predicted-out"

    def predict(src, path):
        run = subprocess.run(["lean", "JointFileProbe.lean"], cwd=editor, env=env | {
            "SOURCE": str(src), "SPELLING": path, "MIDFILE": str(mid), "FINALFILE": str(final)},
            capture_output=True, text=True, check=True)
        return run.stdout.strip()

    cases = {}
    for src in [fixtures / "vexe", fixtures / "zlib-first", debug]:
        path = h["s"]["path"] if src.name == "vexe" else moved.REQUESTED
        fields = list(map(int, predict(src, path).split()))
        assert len(fields) == 5 and fields[-1] == old["cases"][src.name]["observations"]["debug"]
        dest = work / "relocated/bin/trial"
        named, flag = ["--set-rpath", path], ["--no-default-lib"]
        for args in [named, named + flag, flag + named, ["--print-rpath"] + named + flag]:
            shutil.copy2(src, dest)
            prog = moved.run(exe, *args, dest, env=moved.FIXED)
            assert prog.stdout == (b"\n" if "--print-rpath" in args else b"")
            assert dest.read_bytes() == (mid if args == named else final).read_bytes()
        assert moved.sha(final) == old["cases"][src.name]["schedules"]["combined"][0]
        if src == debug:
            native = moved.run(dest, env=moved.FIXED | {"LD_LIBRARY_PATH": h["libdir"]})
            assert native.stdout == b"42 1.3.2 relocated package\n"
        cases[src.name] = dict(source=moved.sha(src), intermediate=moved.sha(mid), output=moved.sha(final),
                               predicted=fields)

    # Each placement subtracts from the physical base of the same LOAD, even though
    # Linux can run these originals at any of the three tested physical addresses.
    def physical(file):
        ph, _, rows, _ = h["directory"](file.read_bytes())
        dyn, = [p for _,p in rows if p[0] == 2]
        (i,load), = [(i,p) for i,p in rows if p[0] == 1 and p[2] <= dyn[2] and dyn[2]+dyn[5] <= p[2]+p[5]]
        return ph+i*56+24,load[4]
    offset, original_base = physical(debug)
    first_bytes = original_base - physical(mid)[1]
    required = original_base - physical(final)[1]
    assert (first_bytes,required) == (312,328)
    installed = moved.FIXED | {"LD_LIBRARY_PATH": str(work/"prefix/lib") + ":" + h["libdir"]}
    limits = {}
    for n in [0,required-1,required]:
        data = bytearray(debug.read_bytes())
        struct.pack_into("<Q",data,offset,n)
        altered = work / "relocated/bin/physical"
        altered.write_bytes(data)
        altered.chmod(0o755)
        assert moved.run(altered,env=installed).stdout == b"42 1.3.2 relocated package\n"
        original = moved.sha(altered)
        predicted = predict(altered,moved.REQUESTED)
        named = ["--set-rpath",moved.REQUESTED]
        path_only = work/"relocated/bin/path-only"
        single = moved.run(exe,*named,"--output",path_only,altered,env=moved.FIXED,check=False)
        result = moved.run(exe,*named,"--no-default-lib",altered,env=moved.FIXED,check=False)
        assert single.returncode == (1 if n < first_bytes else 0)
        if n < required:
            assert predicted == "unqualified" and result.returncode == 1 and moved.sha(altered) == original
        else:
            assert list(map(int,predicted.split())) == cases["zlib-debug"]["predicted"]
            assert result.returncode == 0 and altered.read_bytes() == final.read_bytes()
            assert moved.run(altered,env=moved.FIXED | {"LD_LIBRARY_PATH":h["libdir"]}).stdout == b"42 1.3.2 relocated package\n"
        limits[n] = [original,single.returncode,result.returncode]
    # The loader populates an initializer cell in the source. Its original program still runs.
    data = bytearray(debug.read_bytes())
    tags, _, _, _, _, read = h["s"]["h"]["image"](data)
    cell = tags[25]
    target, = struct.unpack("<Q", read(cell, 8))
    rela, = [section for _,section in h["directory"](data)[3] if section[1] == 4 and section[3] == tags[7]]
    struct.pack_into("<QQq", data, rela[4], cell, 1027, target)
    relocated = work / "relocated/bin/relocated-cell"
    relocated.write_bytes(data)
    relocated.chmod(0o755)
    assert moved.run(relocated, env=installed).stdout == b"42 1.3.2 relocated package\n"
    assert predict(relocated, moved.REQUESTED) == "unqualified"
    original = relocated.read_bytes()
    refused = moved.run(exe, "--set-rpath", moved.REQUESTED, "--no-default-lib", relocated,
                       env=moved.FIXED, check=False)
    assert refused.returncode == 1 and original == relocated.read_bytes()
    result = {k:v for k,v in cost(exe).items() if k in ("lines","sha256","source_bytes")}
    bindings = {p.stem: {"source": moved.sha(p), "olean": moved.sha(editor/(p.stem+".olean"))}
                for p in [HERE/"JointWords.lean", HERE/"JointFile.lean"]}
    return dict(command=result, proof_bindings=bindings, proof_lines={p.stem: len(p.read_text().splitlines()) for p in [HERE/"JointWords.lean", HERE/"JointFile.lean"]},
                cases=cases,physical={"consumed": [first_bytes,required-first_bytes], "trials": limits},relocated_cell=moved.sha(relocated))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-file-law-") as tmp:
        work = Path(tmp)
        print(json.dumps(check(work, *build(work)), indent=2))
