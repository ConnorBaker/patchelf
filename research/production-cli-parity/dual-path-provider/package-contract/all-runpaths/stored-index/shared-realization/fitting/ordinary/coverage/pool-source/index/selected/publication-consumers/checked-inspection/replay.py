"""Replay on a flat frozen 3785 module prefix plus the Lean 4.29.1 SDK bin directory."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SELECTED = HERE.parents[1]
MODEL = SELECTED / "flag-publication/prepared-choice/stored-check-reuse/checked-choice/Certified.lean"
FIXTURE = SELECTED / "moved-versions/after-clean/one-import/plain.so.gz"


def files(work):
    src = gzip.decompress(FIXTURE.read_bytes())
    sections = struct.unpack_from("<Q", src, 40)[0]
    programs = struct.unpack_from("<Q", src, 32)[0]
    phsize, phnum, shsize, shnum = struct.unpack_from("<HHHH", src, 54)
    roleless, broken = bytearray(src), bytearray(src)
    for i in range(shnum):
        row = sections + i * shsize
        if struct.unpack_from("<I", src, row + 4)[0] == 6:
            struct.pack_into("<I", roleless, row + 4, 1)
            struct.pack_into("<I", broken, row + 40, shnum)
    for i in range(phnum):
        row = programs + i * phsize
        if struct.unpack_from("<I", src, row)[0] == 2:
            struct.pack_into("<I", roleless, row, 0)
    for name, data in (("gnu", src), ("roleless", roleless), ("broken", broken)):
        (work / name).write_bytes(data)


def main():
    sdk, prefix = (Path(x).resolve() for x in sys.argv[1:])
    recorded = json.loads((HERE / "verified.json").read_text())
    assert hashlib.sha256(MODEL.read_bytes()).hexdigest() == recorded["CertifiedSHA"]
    assert hashlib.sha256((sdk / "lean").read_bytes()).hexdigest() == recorded["leanSHA"]
    ledger = SELECTED / "flag-publication/prepared-choice/native-3785b44c4/main.json.gz"
    with gzip.open(ledger) as stream:
        frozen = json.load(stream)
    assert frozen["source"] == recorded["parent"]
    found = set()
    pending = ["Patchelf.Elf.MappedPathSet"]
    while pending:
        name = pending.pop()
        if name in found:
            continue
        found.add(name)
        info = frozen["modules"][name]
        pending.extend(info["direct"])
        for suffix, sha in {".lean": info["sourceSHA"], **info["facets"]}.items():
            target = prefix / (name.replace(".", "/") + suffix)
            assert hashlib.sha256(target.read_bytes()).hexdigest() == sha, target
    assert len(found) == recorded["projectModuleCount"]
    with tempfile.TemporaryDirectory(prefix="patchelf-attach-replay-") as name:
        work = Path(name)
        env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
                   LEAN_PATH=str(work) + os.pathsep + str(prefix))
        opts = ["-DwarningAsError=true", "-DmaxHeartbeats=200000"]
        for module in ("Certified", "Attach", "Direct", "Once", "Bridge"):
            src = MODEL if module == "Certified" else HERE / f"{module}.lean"
            dest = work / src.name
            shutil.copyfile(src, dest)
            subprocess.run(["lean", *opts, "-o", module + ".olean", dest.name],
                           cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", module], cwd=work, env=env, check=True)
        subprocess.run(["lean", *opts, HERE / "Audit.lean"], cwd=work, env=env, check=True)
        files(work)
        result = subprocess.check_output(["lean", *opts, "--run", HERE / "Cases.lean",
                                          "gnu", "roleless", "broken"], cwd=work, env=env, text=True)
        assert result.splitlines() == recorded["cases"]
        print(result, end="")


if __name__ == "__main__":
    main()
