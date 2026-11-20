"""Check the two independent source-domain proofs and positional input controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SNAP = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/two-public/fixtures/"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("git", "sdk_bin", "old_prod", "old_research", "new_prod", "new_research"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    git, sdk, op, ol, np, nl = (v.resolve() for v in vars(a).values())
    def read(ref):
        return subprocess.check_output(["git", "-C", git, "show", ref])
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    for prod, target in ((op, "136f2c8e461b22a8275034195a53af0cce08396a"), (np, "3b4421e555b2b22be9f52d69460d98858071be06")):
        assert subprocess.check_output(["git", "-C", prod, "rev-parse", "HEAD"], text=True).strip() == target
    for f, target in ((ol/"Public136.lean", "7c03b64d908a9540dea0ab6929a08e935464acab74174f5c8c8b7985daebacb9"),
                      (nl/"SelectedPublic.lean", "a76b62979965d2ed1381efd32b67f074e65c697dad3173f3d37065416012a008")):
        assert digest(f) == target, f
    old, new = (json.loads((d / "records.json").read_text()) for d in (ol, nl))
    seen, pending = set(), ["OccurrenceSource"]
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        assert old[n] == new[n], n
        seen.add(n)
        for f in old[n]["deps"]:
            dep = f.removesuffix(".olean").replace("/", ".")
            if dep in old:
                pending.append(dep)
    print("identical research records", len(seen), "bindings", sum(len(old[n]["deps"]) for n in seen))
    with tempfile.TemporaryDirectory() as t:
        base = Path(t)
        for n in ("count-one", "absent"):
            (base / n).write_bytes(gzip.decompress(read("02dc39f2:" + SNAP + n + ".gz")))
        paths = subprocess.check_output(["git", "-C", git, "ls-tree", "-r", "--name-only", "3c9f91a4"], text=True)
        generator, = (f for f in paths.splitlines() if f.endswith("/needed-priority-cache-ablation/make.py"))
        (base / "make.py").write_bytes(read("3c9f91a4:" + generator))
        subprocess.run(["python3", "make.py", "count-one"], cwd=base, check=True)
        ids = []
        for name, prod, library, proof in (("old", op, ol, "OldDomain"), ("new", np, nl, "NewDomain")):
            d = base / name
            shutil.copytree(HERE / name, d)
            shutil.copy2(HERE / "SourceDomain.lean", d)
            lake = prod / ".lake"
            env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
                       LEAN_PATH=os.pathsep.join(map(str, (d, library, lake/"build/lib/lean", lake/"packages/Cli/.lake/build/lib/lean"))))
            def run(*args):
                return subprocess.check_output(args, cwd=d, env=env, text=True)
            for m in ("SourceDomain", proof):
                log = run(sdk/"lean", "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o", m+".olean", m+".lean")
                assert "sorryAx" not in log
            print(run(sdk/"leanchecker", "-v", proof).strip())
            ids.append(digest(d/"SourceDomain.olean"))
            controls = run(sdk/"lean", "-DwarningAsError=true", "Control.lean")
            expected = ["../count-one: admitted", "../absent: admitted",
                        "../slack-5a0: source-selected words conflict with retained source bytes",
                        "../verneed-pointer: admitted", "../versym-pointer: admitted"]
            assert controls.splitlines() == expected, controls
            print(name, controls.strip(), sep="\n")
        assert ids[0] == ids[1]
        print("PASS; shared Resource artifact", ids[0])

if __name__ == "__main__":
    main()
