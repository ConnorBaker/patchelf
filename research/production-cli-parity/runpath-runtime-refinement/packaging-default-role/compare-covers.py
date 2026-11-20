"""Compare a default semantic request and separately requested physical rehome covers."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("lake", "mathlib", "compact", "explicit", "cases", "out"):
    p.add_argument("--" + key, type=Path, required=True)
args = p.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
sentinel = b"existing output should survive refusal"
sha = lambda data: hashlib.sha256(data).hexdigest()


def compare(task):
    name, cover, expect = task
    srcdir = args.cases / name
    src = (srcdir / "source").resolve()
    before = sha(src.read_bytes())
    first = out / (name + "-" + cover + ".middle")
    last = out / (name + "-" + cover + ".removed")
    first.write_bytes(sentinel)
    last.write_bytes(sentinel)
    build = args.compact if cover == "old-normal" else args.explicit
    entry = "PackagingAppendMain" if cover == "old-normal" else "PolicyPackageMain"
    options = [] if cover == "old-normal" else [cover]
    text = "shared" if name == "interior-plt-root" else "$ORIGIN/lib"
    cmd = [args.lake.resolve(), "env", "lean", "--run", build.resolve()/"source"/(entry+".lean"),
           *options, src, text, first, last]
    env = {k: os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
    env["LEAN_PATH"] = str((build / "imports").resolve())
    result = subprocess.run(cmd,cwd=args.mathlib,env=env,capture_output=True,text=True,timeout=180)
    assert sha(src.read_bytes()) == before
    accepted = result.returncode == 0
    assert accepted == expect, (name, cover, result.stdout, result.stderr)
    if accepted:
        assert first.read_bytes() == (srcdir / "middle").read_bytes()
        assert last.read_bytes() == (srcdir / "removed").read_bytes()
    else:
        assert first.read_bytes() == last.read_bytes() == sentinel
    return dict(case=name,cover=cover,source=before,request=text,accepted=accepted,
                stderr=result.stderr.strip(),stdout=result.stdout.strip(),
                middle=sha(first.read_bytes()),removed=sha(last.read_bytes()))


tasks = [(case,cover,cover == ("jmprel" if case != "interior-plt-root" else "adjacent") or
          (cover=="old-normal" and case=="interior-plt-root"))
         for case in ("now-2072","lazy-2072","interior-plt-root")
         for cover in ("old-normal","adjacent","jmprel")]
with concurrent.futures.ThreadPoolExecutor(2) as workers:
    records = list(workers.map(compare,tasks))
print(json.dumps(records, indent=2))
