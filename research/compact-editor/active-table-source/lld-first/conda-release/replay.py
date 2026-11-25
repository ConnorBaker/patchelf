"""Replay conda-build's Linux package fixup from the local offline Python wheel cache."""
import argparse
import email
import gzip
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZipFile

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "editor/Main.lean").is_file())
MATRIX = REPO / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix"
PRIOR = MATRIX / "view-dcf73c108/conda"
RECIPE = MATRIX / "resolver-5738d9a6/conda"
HISTORICAL_RELEASE = REPO / "research/compact-editor/resolution-note/repeat/direct-version-occurrences.json"


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def wheelhouse(wheels, cache):
    from packaging.tags import parse_tag, sys_tags
    accepted = set(sys_tags())
    # Pip stores downloaded wheel responses as opaque .body files.
    for ext in ("*.whl", "*.body"):
        for f in sorted(cache.rglob(ext)):
            try:
                with ZipFile(f) as archive:
                    info = next((n.removesuffix("WHEEL") for n in archive.namelist() if n.endswith(".dist-info/WHEEL")), None)
                    if not info:
                        continue
                    meta = email.message_from_bytes(archive.read(info + "WHEEL"))
                    tag = next((t for t in meta.get_all("Tag", []) if accepted.intersection(parse_tag(t))), None)
                    if tag is None:
                        continue
                    stem = info.removesuffix(".dist-info/")
                    name = f.name if ext == "*.whl" else f"{stem}-{tag}.whl"
                    if not (wheels / name).exists():
                        (wheels / name).symlink_to(f)
            except BadZipFile:
                continue


def requirements(house, versions):
    from packaging.requirements import Requirement
    from packaging.utils import canonicalize_name, parse_wheel_filename
    available = {}
    for wheel in sorted(house.iterdir()):
        name, version, _, _ = parse_wheel_filename(wheel.name)
        available.setdefault(name, []).append((version, wheel))
    pending = [Requirement(name + "==" + version) for name, version in versions.items()]
    chosen = {}
    while pending:
        req = pending.pop()
        name = canonicalize_name(req.name)
        if name in {"menuinst", "conda-rattler-solver"}:
            continue  # The historical default Linux build explicitly selects the classic solver.
        if name in chosen:
            assert chosen[name][0] in req.specifier
            continue
        choices = [(v, f) for v, f in available[name] if v in req.specifier and
                   (name not in versions or str(v) == versions[name])]
        chosen[name] = max(choices)
        with ZipFile(chosen[name][1]) as wheel:
            metadata = next(n for n in wheel.namelist() if n.endswith(".dist-info/METADATA"))
            meta = email.message_from_bytes(wheel.read(metadata))
            for r in map(Requirement, meta.get_all("Requires-Dist", [])):
                if not r.marker or r.marker.evaluate():
                    pending.append(r)
    return [f for _, f in chosen.values()]


def bootstrap(args):
    with TemporaryDirectory(prefix="conda-version-env-") as stage:
        work = Path(stage)
        wheels = work / "wheelhouse"
        wheels.mkdir()
        wheelhouse(wheels, args.cache)
        envdir = work / "environment"
        subprocess.run([sys.executable, "-m", "venv", envdir], check=True)
        python = envdir / "bin/python"
        receipt = json.loads(gzip.decompress((PRIOR / "result.json.gz").read_bytes()))
        packages = requirements(wheels, receipt["versions"])
        env = os.environ | {"PIP_CONFIG_FILE": os.devnull, "PIP_NO_INDEX": "1", "PIP_DISABLE_PIP_VERSION_CHECK": "1",
                            "PIP_NO_CACHE_DIR": "1", "PYTHONDONTWRITEBYTECODE": "1"}
        env.pop("CONDARC", None)  # micromamba --no-rc rejects an explicit rc filename.
        subprocess.run([python, "-m", "pip", "install", "--quiet", "--no-index", "--no-deps", *packages], env=env, check=True)
        subprocess.run([python, "-B", __file__, "--installed", "--candidate", args.candidate, "--prior", args.prior,
                        "--release", args.release, "--output", args.output], env=env, check=True)


def compare(args):
    import inspect
    from conda_build import api
    driver = runpy.run_path(str(RECIPE / "replay.py"))
    receipt = json.loads(gzip.decompress((PRIOR / "result.json.gz").read_bytes()))
    assert digest(PRIOR / "replay.py") == receipt["runner_sha256"]
    assert digest(RECIPE / "build.sh") == receipt["recipe_sha256"] and digest(driver["BUILDER"]) == receipt["builder_sha256"]
    versions = {name: importlib.metadata.version(name) for name in receipt["versions"]}
    source = Path(inspect.getfile(api)).parent.parent
    modules = {name: digest(source / name) for name in receipt["conda_build_source"]}
    assert versions == receipt["versions"] and modules == receipt["conda_build_source"]
    release = json.loads(args.release.read_text())
    assert digest(args.candidate) == release["editor_sha256"] and digest(args.prior) == receipt["subjects"]["candidate"]["editor_sha256"]
    installer = Path(shutil.which("micromamba")).resolve()
    assert digest(installer) == receipt["micromamba"]["sha256"]
    reference = receipt["subjects"]["reference"]
    profiles = {}
    with TemporaryDirectory(prefix="conda-version-run-") as stage:
        work = Path(stage)
        for name, expected in reference["sources"].items():
            path = work / name
            path.write_bytes(subprocess.check_output(["git", "-C", REPO, "show", reference["commit"] + ":src/" + name]))
            assert digest(path) == expected
        subprocess.run(reference["compile"], cwd=work, check=True)
        upstream = work / "patchelf"
        assert digest(upstream) == reference["editor_sha256"]
        for name, editor in (("candidate", args.candidate), ("prior", args.prior), ("reference", upstream)):
            prefix = work / "same-prefix"
            prefix.mkdir()
            profiles[name] = driver["one"](prefix, editor.resolve(), installer)
            shutil.rmtree(prefix)
        for p in profiles.values():
            first = profiles["candidate"]
            assert sorted(first["calls"]) == sorted(p["calls"])
            assert all(first[k] == p[k] for k in ("build_prefix", "file_sha256", "public", "processes", "paths"))
    inputs = [RECIPE / "replay.py", RECIPE / "build.sh", driver["BUILDER"], PRIOR / "result.json.gz", args.release.resolve(), Path(__file__)]
    subjects = {"candidate": {"commit": release["commit"], "editor_sha256": release["editor_sha256"]},
                "prior": receipt["subjects"]["candidate"], "reference": reference}
    result = {"subjects": subjects, "versions": versions, "python": sys.version, "conda_build_source": modules,
              "micromamba": receipt["micromamba"], "profiles": profiles,
              "python_distributions": {d.metadata["Name"]:d.version for d in importlib.metadata.distributions()},
              "sources_sha256": {str(p.relative_to(REPO)): digest(p) for p in inputs}}
    args.output.write_bytes(gzip.compress((json.dumps(result, sort_keys=True, indent=2) + "\n").encode(), mtime=0))
    print("Three package builds, six installations and fifteen process results agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache/pip")
    parser.add_argument("--release", type=Path, default=HISTORICAL_RELEASE, help="direct-release manifest for the candidate")
    parser.add_argument("--candidate", type=Path, default=REPO / "editor/.lake/build/bin/patchelf")
    parser.add_argument("--prior", type=Path, default=REPO / "editor/.lake/build/bin/patchelf-dcf73c108")
    parser.add_argument("--output", type=Path, default=HERE / "result.json.gz")
    parser.add_argument("--installed", action="store_true")
    args = parser.parse_args()
    if args.installed:
        compare(args)
    else:
        bootstrap(args)
