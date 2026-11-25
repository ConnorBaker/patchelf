"""Re-elect the debugger locations on the source, earlier CLI, and joint CLI outputs."""
import json
import re
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
previous = runpy.run_path(str(here.parents[1]/"construction/replay.py"))
sys.path.insert(0, str(here.parents[2]/"package-binding"))
import compare


def check(w, candidate):
    old = json.loads((here.parents[1]/"construction/receipt.json").read_text())
    env, _ = compare.compile_reader(w)
    for src, dest in [(here.parent/"FirstRunpath.lean", Path("Editor/FirstRunpath.lean")),
                      (here/"Debug.lean", Path("Debug.lean"))]:
        shutil.copyfile(src, w/dest)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", dest.with_suffix(".olean"), dest],
                       check=True, cwd=w, env=env)
    subprocess.run(["leanchecker", "--fresh", "Debug"], check=True, cwd=w, env=env)
    (w/"previous").mkdir()
    earlier = previous["build"](w/"previous")
    assert previous["digest"](earlier) == old["candidate"]["sha256"]
    fixture = w/"fixture"
    fixture.mkdir()
    previous["h"]["sources"](fixture)
    original = fixture/"vexe-lld"
    files = [original]
    for i, tool in enumerate([earlier, candidate]):
        out = fixture/f"result-{i}"
        subprocess.run([tool, "--set-rpath", previous["path"], "--output", out, original], check=True)
        files.append(out)
    assert [previous["digest"](f) for f in files[:2]] == [old["observations"][k] for k in ("sha256","edited_sha256")]
    observed = subprocess.check_output(["lean", "--run", "Debug.lean", *files], cwd=w, env=env, text=True).splitlines()
    elected = [old["observations"][k]["debug"] for k in ("before_startup_observations","after_startup_observations")]
    assert observed == [f"[{x}] {x}" for x in [*elected, elected[0]]], observed
    tags, _, debug, _, _, _ = previous["h"]["image"](original.read_bytes())
    proc_env = previous["fixed"] | {"LD_PRELOAD":str(fixture/"live.so"),
                                    "ORIGINAL_DEBUG_SLOT":str(debug), "ORIGINAL_INIT_SLOT":str(tags[25])}
    processes = []
    for file in files:
        file.chmod(0o755)
        result = previous["run"](file, env=proc_env)
        values = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)", result.stderr.decode())}
        assert result.stdout == b"42" and values["value"] == 42
        processes.append({k:values[k] for k in ("debug","live","old_live","same_debug","old_writable")})
    assert [(p["debug"],p["live"],p["old_live"],p["same_debug"],p["old_writable"]) for p in processes] == [
        (elected[0],1,1,1,0),(elected[1],1,0,0,0),(elected[0],1,1,1,0)], processes
    return {"processes":processes,"native":previous["digest"](candidate), "files":[previous["digest"](f) for f in files],
            "source_separate_joint":observed}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-debug-meaning-") as tmp:
        print(json.dumps(check(Path(tmp), Path(sys.argv[1]).resolve()), indent=2))
