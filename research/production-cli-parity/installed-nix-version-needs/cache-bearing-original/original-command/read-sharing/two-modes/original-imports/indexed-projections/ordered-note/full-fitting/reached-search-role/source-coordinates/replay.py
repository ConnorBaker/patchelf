"""Replay with arguments COLD_BUILD SDK_BIN FIXTURE_GZ from the public cold packet."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import concurrent.futures
import gzip
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
cold, sdk, fixture = [Path(p).resolve() for p in sys.argv[1:]]
record = json.loads((here / "result.json").read_text())
with TemporaryDirectory() as directory:
    work = Path(directory)
    for name, digest in record["baseline_sources"].items():
        source = here.parent if name == "ReachedJudge" else cold / "src"
        data = (source / (name + ".lean")).read_bytes()
        assert sha256(data).hexdigest() == digest, name
        (work / (name + ".lean")).write_bytes(data)
    for source in (here / "source").glob("*.lean"):
        shutil.copy(source, work)
    subprocess.run(["patch", "-p1", "-i", str(here / "caller.patch")], cwd=work, check=True)
    subprocess.run([sys.executable, here / "reverse.py", work, cold, sdk], check=True)
    def run(*args):
        return subprocess.check_output(args, cwd=work, env=env)
    lib = work / "reverse/lib"
    env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str, [lib, cold / "lib"])))
    for mod in ["ReachedJudge", "RoleAdmission", "PhysicalCases"]:
        run("lean", "-DwarningAsError=true", "-o", lib / (mod + ".olean"), mod + ".lean")
    run("leanchecker", "RoleAdmission")
    run("leanchecker", "LivePublication")
    assert run("lean", "--run", "PhysicalCases.lean").decode().splitlines() == record["numeric_and_alias_controls"]
    data = gzip.decompress(fixture.read_bytes())
    assert sha256(data).hexdigest() == record["input"]
    (work / "source.so").write_bytes(data)
    (work / "outputs").mkdir()
    def public(mode):
        return run("lean", "--run", work / "reverse/src/PublicCases.lean", work / "source.so", work / "outputs", mode).decode()
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        logs = "".join(pool.map(public, ["plain", "force"])).splitlines()
    assert logs == record["literal"]
    for name, digest in record["outputs"].items():
        assert sha256((work / "outputs" / name).read_bytes()).hexdigest() == digest, name
