"""Build the separate-root first RUNPATH command and run its existing package observers."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PRIOR = ROOT / "research/compact-editor/active-table-source/lld-first"
h = runpy.run_path(str(PRIOR / "readers/replay.py"))
run, fixed, path = (h[k] for k in ("run", "FIXED", "REQUEST"))
release = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def build(w, sources=HERE):
    with tarfile.open(fileobj=io.BytesIO(run("git", "archive", release, "editor", cwd=ROOT).stdout)) as tar:
        tar.extractall(w, filter="data")
    editor = w / "editor"
    shutil.copyfile(sources / "FirstRunpath.lean", editor / "Editor/FirstRunpath.lean")
    subprocess.run(["patch", "-s", "-p1", "-i", sources / "entry.patch"], cwd=editor, check=True)
    env = os.environ | {"PATH": str(h["SDK"])+":"+os.environ["PATH"]}
    result = subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=env, capture_output=True)
    log = (result.stdout+result.stderr).decode()
    warnings = set(re.findall(r"^warning: (.*)$",log,re.M))
    expected = {"Editor/StringPool.lean:113:38: `if_true` has been deprecated: Use `ite_true` instead",
                "Editor/Stack.lean:59:31: `dif_neg` has been deprecated: Use `dite_eq_right` instead"}
    if result.returncode or warnings != expected:
        raise RuntimeError(log)
    return editor / ".lake/build/bin/patchelf"


def native_cost(exe):
    editor = exe.parents[3]
    response = exe.with_suffix(".rsp").read_text().splitlines()
    names = [x.split("/ir/")[1].removesuffix('.c.o.export"')+".lean" for x in response if x.endswith('.c.o.export"')]
    return {"bytes":exe.stat().st_size, "sha256":digest(exe), "project_sources":names,
            "project_lean_lines":sum(len((editor/name).read_bytes().splitlines()) for name in names),
            "native_adapter":len((editor/"Editor/output.cpp").read_bytes().splitlines())}


def retained_shrink(work, candidate):
    fixture = HERE.parents[1] / "package-binding/joint"
    png = json.loads((fixture/"nix-libpng.json").read_text())
    provider = Path(png["alternate"])
    assert digest(provider) == png["alternate_sha256"]
    case = json.loads((fixture/"nix-shrink.json").read_text())["cases"]["private"]
    directory = work/"png"
    (directory/"lib").mkdir(parents=True)
    shutil.copyfile(provider, directory/"lib"/provider.name)
    edited = directory/"libpng.so"
    selected = ROOT/"editor/.lake/build/bin/patchelf"
    run(selected,"--set-rpath",case["before_path"],"--output",edited,png["source"])
    assert digest(edited) == case["source_sha256"]
    result = run(candidate,"--print-rpath","--shrink-rpath",edited)
    assert result.stdout == (case["before_path"]+"\n").encode()
    assert digest(edited) == case["outputs"]["selected"]["sha256"]
    assert run(candidate,"--print-rpath",edited).stdout == (case["after_path"]+"\n").encode()
    return {"source":case["source_sha256"],"output":digest(edited),"retained_path":case["after_path"]}


def shadow(output, anchor):
    data = output.read_bytes()
    _, _, ps, _ = h["directory"](data)
    p, = [p for _,p in ps if p[0] == 1 and p[3] <= anchor < p[3]+p[5]]
    offset = p[2]+anchor-p[3]
    rows = []
    for i in range((p[2]+p[5]-offset)//16):
        row = h["DYN"].unpack_from(data,offset+16*i)
        rows.append(row)
        if row[0] == 0:
            return rows
    raise ValueError("unterminated linked table")


def compare(w, exe):
    h["sources"](w)
    src = w/"vexe-lld"
    assert digest(src) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    selected = ROOT/"editor/.lake/build/bin/patchelf"
    out = w/"out"
    out.write_bytes(b"existing destination")
    refused = run(selected, "--set-rpath",path,"--output",out,src,check=False)
    assert refused.returncode == 1 and out.read_bytes() == b"existing destination"
    for opts in ([],["--print-rpath"]):
        result = run(exe,*opts,"--set-rpath",path,"--output",out,src)
        assert result.stdout == (b"\n" if opts else b"") and not result.stderr
        if opts:
            assert digest(out) == edited
        else:
            edited = digest(out)
    assert run(exe,"--print-rpath",out).stdout == path.encode()+b"\n"
    inp = w/"inplace"
    shutil.copyfile(src,inp)
    run(exe,"--set-rpath",path,inp)
    assert digest(inp) == edited
    tags,_,debug,_,_,_ = h["image"](src.read_bytes())
    env = fixed | {"LD_PRELOAD":str(w/"live.so")+":"+str(w/"arrays.so"),
                   "ORIGINAL_DEBUG_SLOT":str(debug),"ORIGINAL_INIT_SLOT":str(tags[25]),"ORIGINAL_FINI_SLOT":str(tags[26])}
    out.chmod(0o755)
    def process(file):
        res = run(file, env=env)
        assert res.stdout == b"42"
        value = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)",res.stderr.decode())}
        assert value["value"] == 42 and value["live"] == 1
        assert value["writable"] == value["old_writable"] == 0 and value["page"] == 4096
        assert value["fixed_init"] == value["active_init"] and value["fixed_fini"] == value["active_fini"]
        return value
    before, after = process(src), process(out)
    assert before["fixed_init"] == after["fixed_init"] and before["fixed_fini"] == after["fixed_fini"]
    assert before["same_debug"] == 1 and after["same_debug"] == after["old_live"] == 0
    verdef = [h["versions"](f) for f in (src,out)]
    assert verdef[0] != verdef[1]
    orig_va, = [p[3] for _,p in h["directory"](src.read_bytes())[2] if p[0] == 2]
    rows, other = shadow(src,orig_va), shadow(out,orig_va)
    assert [29 if t == 10 else t for t,_ in rows] == [t for t,_ in other]
    assert all(x == y for x,y in zip(rows,other) if x[0] not in (5,10))
    guest, moved = w/"reader", w/"edited-reader"
    run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
        "-o",guest.name,PRIOR/"linked-reader.c",cwd=w)
    assert digest(guest) == json.loads((PRIOR/"linked-reader.json").read_text())["cases"]["first"]["sha256"]
    original = run(guest,"").stdout.decode().strip()
    run(exe,"--set-rpath",path,"--output",moved,guest)
    moved.chmod(0o755)
    changed = run(moved,path).stdout.decode().strip()
    assert "linked= active= value=42" in original and f"linked={path} active={path} value=42" in changed
    linked, active = re.findall(r"\w+_table=(0x\w+)",changed)
    assert linked != active and "linked_table="+linked in original
    script = w/"verdef-relocate.sh"
    script.write_bytes(run("git","show",h["SHA"]+":tests/verdef-relocate.sh",cwd=ROOT).stdout)
    script.chmod(0o755)
    baseline = run(script,cwd=w,env=fixed|{"PATCHELF":str(selected),"PATCHELF_DEBUG":"1"},check=False)
    assert baseline.returncode == 1 and b"no suitable startup DYNAMIC mapping" in baseline.stderr
    official = run(script,cwd=w,env=fixed|{"PATCHELF":str(exe),"PATCHELF_DEBUG":"1"})
    assert b"linker 'lld': .gnu.version_d" in official.stdout
    return {"sha256":digest(src),"edited_sha256":edited,"input_bytes":src.stat().st_size,"output_bytes":out.stat().st_size,
            "verdef":verdef,"before_startup_observations":before,"after_startup_observations":after,
            "secondary_rows_before":rows,"secondary_rows_after":other,
            "compiled_reader":{"source":digest(guest),"edited":digest(moved),"before":original,"after":changed},
            "official":{"script_sha256":digest(script),"selected_status":baseline.returncode,"status":official.returncode,"stdout":official.stdout.decode()}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-first-root-replay-") as name:
        root = Path(name)
        candidate = build(root)
        fixture = root/"fixture"
        fixture.mkdir()
        print(json.dumps({"selected_revision":release,"upstream":h["SHA"],"constructor_sha256":digest(HERE/"FirstRunpath.lean"),
                          "entry_sha256":digest(HERE/"entry.patch"),"candidate":native_cost(candidate),
                          "selected":native_cost(ROOT/"editor/.lake/build/bin/patchelf"),"observations":compare(fixture,candidate),
                          "retained_private_png_shrink":retained_shrink(root,candidate)},indent=2))
