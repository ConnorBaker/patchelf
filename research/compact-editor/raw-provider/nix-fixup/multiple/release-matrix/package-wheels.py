"""Repair each versioned wheel with three editors on exactly the same GNU-linked original."""
import argparse
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile
from zipfile import ZipFile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, **kwargs):
    return subprocess.run(argv, check=True, capture_output=True, text=True, **kwargs).stdout


def repair(stage, native, reference, wheel):
    stage.mkdir()
    original = stage / "original.so"
    wrapper = stage / "patchelf"
    wrapper.write_text('''#!/bin/sh
if [ "$1" = "--replace-needed" ]; then
    for file do :; done
    cp "$file" "$ORIGINAL" || exit 1
    printf '%s\\n' "$@" > "$ARGUMENTS" || exit 1
fi
exec "$EDITOR" "$@"
''')
    wrapper.chmod(0o755)
    env = os.environ | dict(EDITOR=str(native), ORIGINAL=str(original), ARGUMENTS=str(stage / "args"),
                            PATH=str(stage) + ":" + os.defpath)
    output = stage / "wheelhouse"
    run([sys.executable, "-m", "auditwheel", "repair", "--plat", "manylinux_2_39_" + platform.machine(),
         "-w", output, wheel], env=env)
    argv = (stage / "args").read_text().splitlines()[:-1] + ["FILE"]
    replace, old, new, force, flag, path, _ = argv
    assert [replace, force, flag] == ["--replace-needed", "--force-rpath", "--set-rpath"]
    repaired, = output.glob("*.whl")
    site = stage / "moved"
    with ZipFile(repaired) as archive:
        archive.extractall(site)
    engine = site / "relocprobe/engine.so"
    provider, = (site / "relocprobe.libs").iterdir()
    assert run([reference, "--print-soname", provider]).strip() == new == provider.name
    mid, sequential = stage / "mid.so", stage / "sequential.so"
    run([native, force, flag, path, "--output", mid, original])
    run([native, replace, old, new, "--output", sequential, mid])
    needed = run([reference, "--print-needed", engine]).splitlines()
    assert new in needed and old not in needed
    assert run([reference, "--print-rpath", engine]).strip() == path
    info = dict(midpoint=digest(mid), published=digest(engine), sequential=digest(sequential),
                sequential_match=engine.read_bytes() == sequential.read_bytes(), printed_needed=needed,
                printed_rpath=path)
    return (argv, digest(original)), (site, provider), info


def restore_archive(wheel, fixture):
    timestamp = datetime.fromisoformat(fixture["zip_local_time"]).timetuple()[:6]
    with ZipFile(wheel) as archive:
        members = [(entry, archive.read(entry)) for entry in archive.infolist()]
    with ZipFile(wheel, "w") as archive:
        for entry, data in members:
            entry.date_time = timestamp
            archive.writestr(entry, data)
    assert digest(wheel) == fixture["sha256"]


def compare(root, tools, package, fixtures):
    results = {}
    for single in (False, True):
        for resident in (False, True):
            name = ("single" if single else "default") + ("-resident" if resident else "-fresh")
            case = root / name
            case.mkdir()
            wheel, original_provider = package["make"](case, single, resident)
            if fixtures:
                restore_archive(wheel, fixtures[name])
            sources, installed, outcomes = {}, {}, {}
            for label, executable in tools.items():
                sources[label], installed[label], outcomes[label] = repair(
                    case / label, executable, tools["reference"], wheel)
            assert sources["reference"] == sources["previous"] == sources["candidate"]
            original_provider.rename(case / "withdrawn")
            for label, (site, provider) in installed.items():
                process = package["BASE"]["load"](site)
                assert (process.returncode, process.stdout) == (0, "73\n")
                provider.rename(site.parent / "withdrawn-bundle")
                process = package["BASE"]["load"](site)
                assert process.returncode == 1 and provider.name in process.stderr
                outcomes[label].update(moved_call=73, withdrawal=process.returncode, withdrawal_name=provider.name)
            assert outcomes["previous"] == outcomes["candidate"] and outcomes["candidate"]["sequential_match"]
            argv, original = sources["reference"]
            results[name] = dict(compound_argv=argv, original=original, wheel=digest(wheel), results=outcomes)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "previous", "candidate"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--work", type=Path, help="empty private directory for reproducing absolute linked RUNPATHs")
    parser.add_argument("--fixtures", type=Path, help="per-case ZIP timestamps and SHA-256 of archived wheel inputs")
    args = parser.parse_args()
    fixtures = json.loads(args.fixtures.read_text()) if args.fixtures else {}
    tools = {role: getattr(args, role).resolve(strict=True) for role in ("reference", "previous", "candidate")}
    root = next(p for p in Path(__file__).resolve().parents if (p / "editor/Main.lean").is_file())
    package = runpy.run_path(str(root / "research/compact-editor/version-interface/source-domain/wheels.py"))
    if args.work is None:
        with tempfile.TemporaryDirectory() as directory:
            print(json.dumps(compare(Path(directory), tools, package, fixtures), indent=2))
    else:
        if not args.work.is_dir() or any(args.work.iterdir()):
            raise ValueError("the replay requires an existing empty workspace")
        print(json.dumps(compare(args.work.resolve(), tools, package, fixtures), indent=2))
