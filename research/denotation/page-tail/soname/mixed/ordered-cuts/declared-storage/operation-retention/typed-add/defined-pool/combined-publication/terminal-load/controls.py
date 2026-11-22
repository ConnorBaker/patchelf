from pathlib import Path
import sys, os, runpy, json, subprocess

repo, sdk, root, g = map(lambda p: Path(p).resolve(), sys.argv[1:])
env = dict(
    os.environ,
    LEAN_PATH=str(root / "lib"),
    LEAN_BIN=str(sdk / "lean"),
    PYTHONDONTWRITEBYTECODE="1",
)


def lean(*args):
    return subprocess.check_output(
        [sdk / "lean", *args], cwd=g / "case61-reback", env=env, text=True
    )


sys.path.insert(0, str(g / "case61-reback"))
cases = runpy.run_path(str(g / "case61-reback/controls.py"))["cases"]
result = cases(root / "role-cases", root / "full61.sh", root / "vm-case", env, lean)
(root / "role-cases.json").write_text(json.dumps(result, indent=2))
