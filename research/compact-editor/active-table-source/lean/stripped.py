"""Replay the exact geometry selected by ordinary SET on a twice-edited Nix executable."""
from pathlib import Path
import hashlib
import json
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
boot = runpy.run_path(str(repo / "research/compact-editor/raw-argv/x86-host/upstream-scripts/resident-7913/package.py"))
selected = repo / "editor/.lake/build/bin/patchelf"
tool = Path(sys.argv[1]).resolve()
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

assert digest(selected) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
assert digest(tool) == "6eaf4cffe29cbb4af34c9c6040d8ce7b94806d66ed8c8d50221ccae72ca5289a"
run = boot["run"]
with tempfile.TemporaryDirectory(prefix="patchelf-stripped-geometry-") as tmp:
    w = Path(tmp)
    path = boot["rpath"](tool, boot["BOOT"])
    before = w / "stripped"
    run(tool, "--page-size", "8192", "--set-rpath", boot["pad"](path,800), "--output", before, boot["BOOT"])
    run(boot["Q"], boot["STRIP"], before)
    layout = boot["layout"](before)
    assert layout["phoff"] == 0x4a000 and layout["phnum"] == 14
    results = {"input": digest(before), "layout_native": digest(tool), "old_native": digest(selected), "cases": {}}
    for n in (1600, 799, 801):
        request = boot["pad"](path,n)
        target, out, ref = w / "target", w / "out", w / "ref"
        target.write_text(request)
        for writer,destination in [(tool,out),(selected,ref)]:
            run(writer, "--set-rpath", request, "--output", destination, before)
        assert out.read_bytes() == ref.read_bytes() and boot["rpath"](tool,out) == request
        assert run(boot["Q"], out, "--version").stdout == b"patchelf 0.19.2\n"
        probe = run("lean","-DwarningAsError=true","--run",here / "stripped.lean",before,target,out).stdout.decode().splitlines()
        kept_pool = n == 799
        pool_size = 5036 if kept_pool else 5036+n+1
        assert probe[0].startswith(f"pool 5036->{pool_size} spans=16 tails=[false, false, false]")
        assert probe[0].endswith("stagePublic=true") and ("placement=[]" in probe[0]) == kept_pool
        assert len(probe) == 3
        for policy, line in zip(["true","false"], probe[1:], strict=True):
            election = "false" if kept_pool else "true"
            assert line == (f"{policy} pool@394056/4588360 fixed=[(32, 8), (56, 2)] leading=82992 "
                            f"fields=5 kept=true winner={election} public={election}")
        assert boot["layout"](out)["phoff"] == (303104 if kept_pool else 393216)
        if n == 1600:
            libc = boot["rpath"](tool, boot["XZ"]).split(":")[-1]
            work = boot["xz_work"](w / "xz", [[boot["Q"],out]], libc, 8192, 1600)
            results["relocated_xz"] = {key: work[key] for key in ("compressed_sha256","origin_provider","withdrawn_status")}
        results["cases"][n] = {"output": digest(out), "target": digest(target), "phoff": boot["layout"](out)["phoff"],
                                "length": out.stat().st_size, "geometry": probe}
    print(json.dumps(results,indent=2,sort_keys=True))
