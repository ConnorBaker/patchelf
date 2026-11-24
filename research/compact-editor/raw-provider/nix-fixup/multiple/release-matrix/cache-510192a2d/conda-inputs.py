"""Let each conda-build invocation see the same absolute build prefix and record its elected ELF inputs."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import tempfile


def compare(root, role, binaries, check, installer):
    measured = {}
    for label, native in binaries.items():
        work = root / role
        work.mkdir()
        try:
            home, tools = work / "home", work / "tools"
            home.mkdir()
            tools.mkdir()
            journal = work / "observed"
            editor = tools / "patchelf"
            editor.write_text("#!/bin/sh\nfor file do :; done\n" +
                              'digest=$(/usr/bin/sha256sum "$file") || exit 1\n' +
                              'printf "%s %s %s\\n" "$1" "${digest%% *}" "${file##*/}" >> ' +
                              shlex.quote(str(journal)) + "\nexec " + shlex.quote(str(native)) + ' "$@"\n')
            editor.chmod(0o755)
            env = os.environ | dict(HOME=str(home), CONDA_ROOT_PREFIX=str(work / "empty"),
                                    CONDA_PKGS_DIRS=str(work / "cache"), CONDA_ENVS_PATH=str(work / "envs"),
                                    CONDA_SOLVER="classic", CONDA_OFFLINE="true", PATH=str(tools) + ":" + os.defpath)
            result = check(work, role, env, installer)
            observed = {}
            for line in journal.read_text().splitlines() if journal.exists() else []:
                operation, digest, file = line.split()
                observed.setdefault(file, []).append([operation, digest])
            expected = {}
            for option, *_, file in result["editor_calls"]:
                expected.setdefault(file, []).append(option)
            assert {f: [op for op, _ in vals] for f, vals in observed.items()} == expected
            measured[label] = dict(elected=observed, exit_codes=result["exit_codes"],
                                   path_tag=result["path_tag"], registered=result["registered_package"])
        finally:
            shutil.rmtree(work)
    assert measured["reference"] == measured["previous"] == measured["candidate"]
    return measured


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("reference", "previous", "candidate"):
        parser.add_argument(label, type=Path)
    args = parser.parse_args()
    tools = {k: p.resolve(strict=True) for k, p in vars(args).items()}
    root = next(p for p in Path(__file__).resolve().parents if (p / "editor/Main.lean").is_file())
    check = runpy.run_path(str(root / "research/compact-editor/version-interface/conda-post/replay.py"))["check"]
    installer = shutil.which("micromamba")
    assert installer
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        roles = ("default", "explicit", "LIEF", "disabled", "LIEF-rpath")
        print(json.dumps({role: compare(work, role, tools, check, installer) for role in roles}, indent=2))
