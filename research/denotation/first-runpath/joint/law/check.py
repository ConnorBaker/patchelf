"""Cold-check the scan laws and measure their premises on the exact upstream original."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PIN = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
FIXTURE = ROOT / "research/compact-editor/active-table-source/lld-first/readers/replay.py"


def check(work):
    h = runpy.run_path(str(FIXTURE))
    env = {"PATH": str(h["SDK"]) + ":" + os.defpath, "LEAN_PATH": str(work), "LC_ALL": "C"}
    sources = {}

    def compile_module(module):
        dest = Path(*module.split(".")).with_suffix(".lean")
        if module in sources:
            return
        data = ((HERE / dest).read_bytes() if module == "Anchored" else
                subprocess.check_output(["git", "-C", ROOT, "show", f"{PIN}:editor/{dest}"]))
        for dep in re.findall(rb"^import (Editor\.[\w.]+)", data, re.M):
            compile_module(dep.decode())
        (work/dest).parent.mkdir(exist_ok=True, parents=True)
        (work/dest).write_bytes(data)
        flags = ["-DwarningAsError=true"] if module == "Anchored" else []
        subprocess.run(["lean", *flags, "-o", dest.with_suffix(".olean"), dest], cwd=work, env=env, check=True)
        sources[module] = len(data.splitlines())

    compile_module("Anchored")
    subprocess.run(["leanchecker", "--fresh", "Anchored"], cwd=work, env=env, check=True)
    h["sources"](work)
    package = FIXTURE.parents[1] / "package"
    sys.path.insert(0, str(package))
    import moved
    import installed_zlib
    w = work / "zlib"
    w.mkdir()
    moved.build(w)
    installed_zlib.installed(w, {"lean":moved.LEAN, "upstream":w/"upstream"}, moved.OLD,
                             moved.REQUESTED, moved.live, moved.write)
    zlib = json.loads((HERE.parents[1]/"package/results.json").read_text())
    expected = [(work/"vexe-lld", "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"),
                (w/"zlib-first", zlib["subjects"]["selected"]["first"]["source"])]
    for path, sha in expected:
        b = path.read_bytes()
        assert hashlib.sha256(b).hexdigest() == sha
        tags, _, debug, _, _, read = h["image"](b)
        _, _, segments, _ = h["directory"](b)
        owner, = [p for _,p in segments if p[0] == 2]
        root, size = owner[3], owner[5]
        symbols = subprocess.check_output(["readelf", "-sW", path]).splitlines()
        compiled, = [int(line.split()[1],16) for line in symbols if line.split()[-1:] == [b"_DYNAMIC"]]
        assert compiled == root
        rows = list(h["DYN"].iter_unpack(read(root,size)))
        prior = h["DYN"].unpack(read(root-16,16))
        ordinal, = [i for i,(t,_) in enumerate(rows) if t == 21]
        assert rows[-1][0] == 0 and all(t not in (0,29) for t,_ in rows[:-1])
        assert debug == root+16*ordinal+8 and root-16 == tags[26] and root-8 == tags[25]
        assert prior[0] not in {0,29,*tags}
        print(json.dumps({"source":sha, "declared_cells":len(rows), "root":root, "debug_ordinal":ordinal,
                          "preceding_pair":prior, "full_compiled_target_stop":root+size}))
    print(json.dumps({"imported_lean":sum(sources.values())-sources["Anchored"], "proof_lean":sources["Anchored"]}))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-anchored-source-") as tmp:
        check(Path(tmp))
