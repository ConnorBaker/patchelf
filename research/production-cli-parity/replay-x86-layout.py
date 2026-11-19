#!/usr/bin/env python3
"""Run four upstream x86-64 layout oracles through an explicit guest interpreter."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
CASES = ("executable-page-growth", "header-load-pht-growth", "strip-gap-rewrite", "executable-header-rewrite")
FIXTURES = ("main-no-pie", "main-no-pie-rpath", "many-syms-no-pie", "notes-after-interp",
            "libfoo.so", "libbar.so", "libmany-syms.so")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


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
    if any(digest(work / name) != hash_value for name, hash_value in sources.items()):
        raise ValueError("A source fixture changed")
    report = dict(upstream=UPSTREAM, executable=digest(args.exe), qemu=digest(args.qemu),
                  strip=digest(args.strip), fixtures=sources, cases=rows)
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
