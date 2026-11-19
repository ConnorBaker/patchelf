#!/usr/bin/env python3
"""Run four upstream x86-64 layout oracles through an explicit guest interpreter."""
import argparse
import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess

UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
CASES = ("executable-page-growth", "header-load-pht-growth", "strip-gap-rewrite", "executable-header-rewrite")
FIXTURES = ("main-no-pie", "main-no-pie-rpath", "many-syms-no-pie", "notes-after-interp",
            "libfoo.so", "libbar.so", "libmany-syms.so")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def observe_strip_inputs(args, work, env):
    """Continue through GNU strip when its script's intermediate layout assumption differs."""
    stages = work / "strip-guests"
    stages.mkdir()
    def guest_result(path):
        guest = subprocess.run([args.qemu, "-L", args.sysroot, "-E",
                                f"LD_LIBRARY_PATH={args.fixture_dir.resolve()}", path],
                               env=env, capture_output=True, timeout=30)
        return dict(guest_status=guest.returncode, guest_stdout=guest.stdout.decode(errors="replace"),
                    guest_stderr=guest.stderr.decode(errors="replace"))

    original = work / "main-no-pie-rpath"
    observations = [dict(stage="source", input=digest(original), **guest_result(original))]
    for page, size in ((8192, 1600), (65536, 16000)):
        steps = (
            ("first", [args.exe, "--page-size", str(page), "--set-rpath", "0" * 800]),
            ("strip", [args.strip]),
            ("second", [args.exe, "--set-rpath", "0" * size]),
        )
        source = original
        for name, command in steps:
            target = stages / f"{page}-{name}"
            # Run each ordinary tool in-place on a separate copy of the last output.
            shutil.copy2(source, target)
            edit = subprocess.run([*command, target], env=env, capture_output=True)
            result = dict(page_size=page, stage=name, input=digest(source), status=edit.returncode,
                          stderr=edit.stderr.decode(errors="replace"), output=digest(target))
            observations.append(result)
            if edit.returncode:
                break
            result.update(guest_result(target))
            source = target
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "fixture-dir", "exe", "qemu", "sysroot", "strip", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(exist_ok=False)
    work = out / "tests"
    scripts = out / "scripts"
    for directory in (work, scripts, out / "src"):
        directory.mkdir()
    (out / "src/patchelf").symlink_to(args.exe.resolve())
    sources = {}
    for name in FIXTURES:
        source = (args.fixture_dir / name).resolve()
        (work / name).symlink_to(source)
        sources[name] = digest(source)

    env = {key: os.environ[key] for key in ("PATH", "LD_LIBRARY_PATH") if key in os.environ}
    env.update(LC_ALL="C", QEMU=str(args.qemu.resolve()), SYSROOT=str(args.sysroot.resolve()),
               STRIP=str(args.strip.resolve()))
    guard = 'if test "$(uname -m)" != x86_64 || test "$(uname)" != Linux; then\n    exit 77\nfi'
    rows = []
    for name in CASES:
        src = subprocess.check_output(["git", "-C", args.repo, "show", f"{UPSTREAM}:tests/{name}.sh"])
        script = scripts / (name + ".sh")
        body = src.decode()
        if body.count(guard) != 1:
            raise ValueError(f"Unexpected host condition in {name}")
        body = body.replace(guard, "")
        lines = []
        for line in body.splitlines(keepends=True):
            if line.strip() == '"${SCRATCH}/main"':
                line = line.replace('"${SCRATCH}/main"', '"$QEMU" -L "$SYSROOT" "${SCRATCH}/main"')
            elif 'LD_LIBRARY_PATH=. "${SCRATCH}/main"' in line:
                line = line.replace('LD_LIBRARY_PATH=. "${SCRATCH}/main"',
                                    'LD_LIBRARY_PATH=. "$QEMU" -L "$SYSROOT" "${SCRATCH}/main"')
            elif 'ln -s "${interpreter}" "${newInterpreter}"' in line:
                line = line.replace('ln -s "${interpreter}"', 'ln -s "$SYSROOT/${interpreter}"')
            lines.append(line)
        script.write_text("".join(lines))
        with (out / (name + ".log")).open("wb") as log:
            result = subprocess.run(["sh", "-ex", script], cwd=work, env=env,
                                    stdout=log, stderr=subprocess.STDOUT)
        target = work / "scratch" / name / "main"
        rows.append(dict(name=name, status=result.returncode, upstream_script=hashlib.sha256(src).hexdigest(),
                         guest_script=digest(script), output=digest(target) if target.is_file() else None))
        print(name, result.returncode, flush=True)
    guests = observe_strip_inputs(args, work, env)
    if any(digest(work / name) != hash_value for name, hash_value in sources.items()):
        raise ValueError("A source fixture changed")
    report = dict(upstream=UPSTREAM, executable=digest(args.exe), qemu=digest(args.qemu),
                  strip=digest(args.strip), fixtures=sources, cases=rows, strip_guests=guests)
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
