"""Replay the source-qualified version arm on an existing field-image proof prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
growth = repo / "research/production-cli-parity/nix-occupied-version-slot/interior-application/table-placement/growing-command-model/source"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", required=True, type=Path)
parser.add_argument("--prepared", required=True, type=Path,
                    help="coherent field-image prefix used by the observer, reelection and finished-allocation replays")
args = parser.parse_args()
prefix = args.prepared.resolve()
sdk = args.sdk.resolve() / "bin"
bindings = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
sha = lambda b: hashlib.sha256(b).hexdigest()

with tempfile.TemporaryDirectory(prefix="mips-version-replay-") as temp:
    d = Path(temp)
    dirs = [d, prefix / "finish", prefix / "election", prefix / "impl", prefix / "base", prefix]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, dirs)), PATH=str(sdk) + os.pathsep + os.environ["PATH"])
    def run(*cmd, **options):
        return subprocess.run(cmd, cwd=d, env=env, capture_output=True, text=True, **options)
    files = ["AuxiliaryFoldEq", "FreshPool", "PoolRecords", "ParentFold", "ParentTransport", "LinkedSlot",
             "Worlds", "WorldRole", "CountedTail", "SuccessSteps", "MipsVersionSections", "LinkedOriginal",
             "MipsVersionChain", "MipsVersionRole", "MipsSymbolInputs", "MipsSymbolReader", "MipsSymbolPlan",
             "MappedOriginal", "RoleOriginal", "RefsOriginal", "MipsFullVersions", "MipsVersionPublication",
             "MipsVersionCases", "VersionContrast"]
    for module in files:
        candidates = (here, growth, here.parent / "page-worlds/source", here.parent / "finished-allocation")
        source = next((p / (module + ".lean")).read_bytes() for p in candidates if (p / (module + ".lean")).is_file())
        if module == "LinkedSlot":
            source = source.replace(b"import SlotMapped\nimport SectionSupport\n", b"import PoolRecords\n", 1)
        assert sha(source) == bindings[module]["source"], module
        file = d / (module + ".lean")
        file.write_bytes(source)
        deps = run(sdk / "lean", "--deps", file, check=True)
        names = {}
        for dep in map(Path, deps.stdout.splitlines()):
            if dep.is_relative_to(sdk.parent):
                continue
            owner = next(p for p in dirs if dep.is_relative_to(p))
            name = ".".join(dep.relative_to(owner).with_suffix("").parts)
            names[name] = sha(dep.read_bytes())
        assert names == bindings[module]["direct"], module
        output = d / (module + ".olean")
        proc = run(sdk / "lean", "-DwarningAsError=true", "-o", output, file)
        if proc.returncode:
            raise RuntimeError(proc.stdout + proc.stderr)
        assert sha(output.read_bytes()) == bindings[module]["artifact"], module
    for module in ["MipsFullVersions", "MipsVersionPublication", "MipsVersionCases", "RoleOriginal"]:
        run(sdk / "leanchecker", module, check=True)
    (d / "Run.lean").write_text("import MipsVersionCases\n")
    cases = json.loads((here / "cases.json").read_text())
    for name in ("free.elf", "occupied.elf", "provider.elf.prepared"):
        data = (prefix / name).read_bytes()
        assert sha(data) == cases[name]["source"]
        (d / name).write_bytes(data)
    edits = {"provider-shares-path": (0x528, 0xcd), "aux-shares-suffix": (0x53c, 0xce),
             "provider-shares-aux": (0x528, 0xac), "malformed-aux": (0x53c, 0xfff)}
    for name, (offset, value) in edits.items():
        data = bytearray((d / "free.elf").read_bytes())
        struct.pack_into("<I", data, offset, value)
        (d / name).write_bytes(data)
    for key, case in cases.items():
        file = d / case["file"]
        assert sha(file.read_bytes()) == case["source"]
        if key == "version-halfword":
            proc = run(sdk / "lean", "--run", d / "VersionContrast.lean", file)
        else:
            request = d / "request"
            request.write_bytes(bytes.fromhex(case["request"]))
            proc = run(sdk / "lean", "--run", d / "Run.lean", file, "--request-file", request)
        assert (proc.returncode, (proc.stdout + proc.stderr).strip()) == (case["code"], case["result"]), key
    print(f"{len(cases)} controls and four kernel endpoints reproduced")
