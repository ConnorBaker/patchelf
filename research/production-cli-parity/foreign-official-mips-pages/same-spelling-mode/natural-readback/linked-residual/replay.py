"""Replay with the selected f400 Capture/ModeColumns parent on LEAN_PATH."""
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
fixtures = here.parents[2] / "mode-only/native-799efe3a/fixtures"
expected = {
    "occupied.elf": ("3198294b42d846bf7e7d06896ac9f39b917acfed656c6b0ec25ab65d11fdd29a", "5, 1"),
    "free.elf": ("763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea", "5, 1"),
    "provider.elf.prepared": ("3d649928250fb34127f8b565a0e1ba0b40f71f997aefeaf27baf52f44b4030a4", "4, 0"),
    "provider.elf.occupied": ("b957eb243a2a355c1eec52d7afeb4ac6e6d04f278b02808d715e0a4608499af4", "4, 0"),
}
with tempfile.TemporaryDirectory() as tmp:
    dest = Path(tmp)
    parent = os.environ["LEAN_PATH"]
    env = {**os.environ, "LEAN_PATH": tmp + os.pathsep + parent}
    for line in (here / "parents.sha256").read_text().splitlines():
        digest, name = line.split()
        path = next(Path(root) / name for root in parent.split(os.pathsep) if (Path(root) / name).is_file())
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, path
    for mod in ("LinkedSupport", "LinkedVersions", "ModeResidual"):
        shutil.copyfile(here / (mod + ".lean"), dest / (mod + ".lean"))
        subprocess.run(["lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"], cwd=dest, env=env, check=True)
    for mod in ("LinkedVersions", "ModeResidual"):
        subprocess.run(["leanchecker", mod], cwd=dest, env=env, check=True)
    for name, (digest, _) in expected.items():
        data = gzip.decompress((fixtures / (name + ".gz")).read_bytes())
        assert hashlib.sha256(data).hexdigest() == digest, name
        (dest / name).write_bytes(data)
    env["MODE_VERSION_FILES"] = " ".join(expected)
    result = subprocess.check_output(["lean", "-DwarningAsError=true", str(here / "Probe.lean")], cwd=dest, env=env, text=True)
    want = [f"(some {name}) {tag} Except.ok ([1], {counts})" for name, (_, counts) in expected.items() for tag in (15,29)]
    assert result.splitlines() == want, result
    print(result, end="")
