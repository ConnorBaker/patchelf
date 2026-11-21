"""Check a source-bound c326 lower, rebuild the research leaves, and replay the controls."""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--lower", type=Path, required=True, help="Selected c326 product and five ParentTransport research dependencies")
p.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
a = p.parse_args()
base = Path(__file__).resolve().parent
lower = a.lower.resolve()
sdk = a.sdk.resolve()
graph = json.loads(gzip.decompress((base / "bindings.json.gz").read_bytes()))
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
overlay = {x.stem for x in (base / "source").glob("*.lean")}
order = list(__import__("graphlib").TopologicalSorter({k: list(v["deps"]) for k, v in graph.items()}).static_order())

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str, (work, lower))))
    def run(cmd):
        return subprocess.check_output(cmd, cwd=work, env=env, text=True)
    for name in order:
        rec = graph[name]
        rel = Path(*name.split("."))
        root = work if name in overlay else lower
        src = root / rel.with_suffix(".lean")
        if name in overlay:
            shutil.copyfile(base / "source" / src.name, src)
        assert sha(src) == rec["source"], name
        seen = {}
        for raw in run([sdk / "lean", "--deps", src]).splitlines():
            path = Path(raw)
            for folder in (work, lower):
                if path.is_relative_to(folder):
                    mod = ".".join(path.relative_to(folder).with_suffix("").parts)
                    seen[mod] = sha(path)
                    break
            else:
                assert path.resolve().is_relative_to(sdk.parent / "lib/lean"), raw
        assert seen == rec["deps"], (name, seen, rec["deps"])
        if "artifact" in rec:
            artifact = src.with_suffix(".olean")
            if name in overlay:
                log = run([sdk / "lean", "-DwarningAsError=true", "-o", artifact.name, src.name])
                assert "sorryAx" not in log, name
            assert sha(artifact) == rec["artifact"], name
    run([sdk / "leanchecker", "BothGuards"])
    orig = work / "cpp-cache"
    orig.write_bytes(gzip.decompress((base / "cpp-cache.gz").read_bytes()))
    assert sha(orig) == "e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382"
    alias = bytearray(orig.read_bytes())
    for i, value in json.loads((base / "alias-edits.json").read_text()):
        alias[i] = value
    (work / "version-alias.so").write_bytes(alias)
    assert sha(work / "version-alias.so") == "2ea0324cbe9a1c03f3558f70c00495fad466517d7b302b54f3ee2b4440651e10"
    for name, files, expected in [("Run", ["cpp-cache", "version-alias.so"], "results.log"),
                                  ("DebugControl", ["cpp-cache"], "debug-control.log")]:
        assert run([sdk / "lean", "-DwarningAsError=true", "--run", name + ".lean", *files]) == (base / expected).read_text(), name
    print("BothGuards kernel, exact source and import bindings, four normal stages and debugger control passed")
