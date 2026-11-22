"""Replay the two byte choices and full hashes over the pinned SET templates."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
ONE = HERE.parent
PACKAGE = ONE.parent
PIN = "4ccd833ed8c5e49da2584706ae142dc0ceb9960d"


def source(pin, path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{pin}:{path.relative_to(ROOT)}"], text=True)


def replay(w, sdk):
    sched = source(PIN, PACKAGE / "source-schedule/Schedule.lean")
    (w/"Schedule.lean").write_text(sched)
    (w/"Apply.lean").write_text(source(PIN, PACKAGE/"source-schedule/Apply.lean"))
    subprocess.run(["patch","--dry-run","-s","-p1","-i",HERE/"replacement.patch"], cwd=w, check=True)
    definition = sched[sched.index("def preferred "):sched.index("\ntheorem preferredSound")]
    (w/"Frozen.lean").write_text("import Infix\nnamespace SourceWindow\n" + definition + "\nend SourceWindow\n")
    for name in ("FileByte", "Infix", "CoreInfix", "Preferred", "Agreement", "Compatibility"):
        path = (HERE if name in ("Preferred", "Agreement", "Compatibility") else ONE)/f"{name}.lean"
        body = (path.read_text() if path.parent == HERE else
                source("b4904e0660baf4cdf7b6dbd5b3f16d1a49b058e1" if name == "CoreInfix" else PIN, path))
        (w/path.name).write_text(body)
    env = os.environ | {"LEAN_PATH": str(w), "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
    for name in ("FileByte", "Infix", "Frozen", "CoreInfix", "Preferred", "Agreement", "Compatibility"):
        subprocess.run([sdk/"lean", f"-DwarningAsError={'false' if name=='FileByte' else 'true'}",
                        "-o", f"{name}.olean", f"{name}.lean"], cwd=w, env=env, check=True)
    subprocess.run([sdk/"leanchecker", "--fresh", "Agreement"], cwd=w, env=env, check=True)
    windows = json.loads(source(PIN, PACKAGE/"windows.json"))
    cases = json.loads(source(PIN, PACKAGE/"source-schedule/verified.json"))["controls"]
    key = Path(windows["overlap-115"]["references"][0]).name[:32]
    for label, site, mask in ([(x,482,m) for x in ("overlap","separated") for m in (127,191,255)] +
                              [("header",p,m) for p in (56,58) for m in (0,255)]):
        header = label == "header"
        template = Path(windows["separated-51" if header else label+"-115"]["registered"])
        name = f"header-{site}-{mask}" if header else f"{label}-fallback-{mask}"
        expected = cases[name]
        if not header:
            assert sha256(template.read_bytes()).hexdigest() == cases[label+"-template"]["sha256"]
        out = w/name
        result = subprocess.check_output([sdk/"lean","--run",HERE/"Check.lean",template,key,str(site),str(mask),out],
                                         cwd=w,env=env,text=True).strip()
        if header and mask == 0:
            assert result == f"(some {template.read_bytes()[site]}) / ascending (some 0)"
        assert out.exists() == (expected["exit"] == 0)
        digest = sha256(out.read_bytes()).hexdigest() if out.exists() else None
        assert digest is None or digest == expected["sha256"], (name, digest)
        print(name, result, digest)
    print(subprocess.check_output([sdk/"lean","--version"], text=True).strip())


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk_bin",type=Path)
    with TemporaryDirectory(prefix="core-preferred-") as d:
        replay(Path(d),ap.parse_args().sdk_bin.resolve())
