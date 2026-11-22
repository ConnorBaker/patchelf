"""Reconstruct every source and check the extended public theorem on a d111 normal donor."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "public-contracts"
sys.path.insert(0, str(BASE))
from materialize import materialize, sha
from extended_cases import fixtures
import independent


def sources(folder, donor):
    """The four modified clients share the text and placement authority of d4c810b56."""
    prior = runpy.run_path(str(BASE / "replay.py"))
    native = folder / "native"
    native.mkdir()
    normal = json.loads(gzip.decompress(prior["SDK_GRAPH"].read_bytes()))["modules"]
    prior["authenticate"](donor, normal, native)
    materialize(folder, native, normal)
    sealed = folder / "sealed"
    sealed.mkdir()
    for name in ["CleanCase", "SupportedFinish", "CutWire", "CutReadback"]:
        shutil.copyfile(folder / "unforced" / (name + ".lean"), sealed / (name + ".lean"))
    subprocess.run(["patch", "--quiet", "-p0", "-i", HERE / "consumer.patch"], cwd=sealed, check=True)
    for name in ["ActivePrefix", "ValidityReads", "StoredReads", "StorageOwner", "RecoveredFile", "EmptyRestore"]:
        shutil.copyfile(HERE / (name + ".lean"), sealed / (name + ".lean"))
    shutil.copyfile(HERE.parent / "StorageBacking.lean", sealed / "StorageBacking.lean")
    shutil.copyfile(HERE.parent / "sparse-emission/StagedStorage.lean", sealed / "StagedStorage.lean")
    # These four additional proof-only product sources are pinned by the fuller theorem.
    ledger = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
    for name, entry in ledger["modules"].items():
        rel = Path(*name.split(".")).with_suffix(".lean")
        if name.startswith("Patchelf.") and not (native / rel).exists():
            path = native / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(subprocess.check_output(["git", "-C", HERE, "show", "d11194a45377c8ad22f607ec3401e7c16eb21619:lean/" + rel.as_posix()]))
        path = next(p / rel for p in [sealed, folder / "unforced", native] if (p / rel).is_file())
        assert sha(path) == entry["source"], name
    cases = folder / "cases"
    cases.mkdir()
    fixtures(cases)
    for alias, file in {"width40-":"width40", "width41-":"width41", "width96-":"width96",
                        "width96-160-200":"two", "width96-zero-hole":"zero-hole"}.items():
        shutil.copyfile(cases / file, cases / alias)


def retained_force(work, sdk):
    """Keep the actual-priority and alternate covered FORCE scopes in distinct imports."""
    import os
    old = json.loads(gzip.decompress((BASE / "bindings.json.gz").read_bytes()))
    new = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))["modules"]
    normal = json.loads(gzip.decompress((HERE.parent / "normal-native-d11194a45/main.json.gz").read_bytes()))["modules"]
    expected = json.loads(gzip.decompress((HERE / "joint-bindings.json.gz").read_bytes()))
    collect = runpy.run_path(str(HERE.parents[1] / "from-original/prepared/bind.py"))["collect"]
    for view in ["actual", "covered"]:
        stage = work / ("joint-" + view)
        stage.mkdir()
        scopes = [stage, work / "checked", work / "native"]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, scopes)))
        graph = expected[view]["modules"]
        seen = set(new) | set(normal)
        def compile_module(n):
            if n in seen:
                return
            m = graph[n]
            for dependency in m["direct"]:
                compile_module(dependency)
            rel = Path(*n.split(".")).with_suffix(".lean")
            src = BASE / ("join-" + view + ".lean") if n == "Combined" else work / view / rel
            assert sha(src) == old["joint-" + view]["modules"][n]["source"] == m["source"]
            (stage / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, stage / rel)
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel],
                           cwd=stage, env=env, check=True)
            assert all(sha((stage/rel).with_suffix(ext)) == h for ext,h in m["facets"].items())
            seen.add(n)
        compile_module("Combined")
        subprocess.run([sdk / "leanchecker", "Combined"], cwd=stage, env=env, check=True)
        assert collect(["Combined"], scopes, sdk, HERE.parent / "normal-native-d11194a45/main.json.gz") == expected[view]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin")
    parser.add_argument("donor", type=Path, help="matching normal d111 project source and compiler files")
    parser.add_argument("--cases", action="store_true", help="also compare the complete native/qualifier matrix")
    parser.add_argument("--joint", action="store_true", help="also rebuild both retained FORCE imports")
    args = parser.parse_args()
    sdk = args.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix="declared-extended-") as tmp:
        folder = Path(tmp)
        sources(folder, args.donor.resolve())
        output = independent.verify(folder, sdk, folder)
        assert output == json.loads((HERE / "independent.json").read_bytes())
        checked = folder / "checked"
        import os
        env = dict(os.environ, LEAN_PATH=f'{checked}:{folder / "native"}')
        subprocess.run([sdk / "lean", "-DwarningAsError=true", HERE / "Audit.lean"], cwd=checked, env=env, check=True)
        if args.joint:
            retained_force(folder, sdk)
        if args.cases:
            from extended_cases import run
            case_work = folder / "observations"
            case_work.mkdir()
            assert run(sdk, [checked,folder / "native"], case_work) == json.loads((HERE / "controls.json").read_bytes())
        print("Verified public source, compiled dependencies, kernel and original-file controls.")
