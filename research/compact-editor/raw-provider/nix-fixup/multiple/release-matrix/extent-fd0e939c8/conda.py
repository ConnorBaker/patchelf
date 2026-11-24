"""Use the preceding release's fixed absolute Conda prefix and real instrumented check."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import runpy
import shutil


def replay(work, tools):
    packet = Path(__file__).resolve().parent
    compare = runpy.run_path(str(packet.parent / "cache-510192a2d/conda-inputs.py"))["compare"]
    root = next(p for p in packet.parents if (p / "editor/Main.lean").is_file())
    check = runpy.run_path(str(root / "research/compact-editor/version-interface/conda-post/replay.py"))["check"]
    installer = shutil.which("micromamba")
    assert installer and work.is_dir() and not any(work.iterdir())
    roles = ("default", "explicit", "LIEF", "disabled", "LIEF-rpath")

    def recipe(role):
        archives = {}
        labels = iter(tools)
        def with_archive(work, choice, env, installer):
            label = next(labels)
            archives[label] = check(work, choice, env, installer)
            return archives[label]
        measured = compare(work, role, tools, with_archive, installer)
        return role, dict(raw=archives, before_calls=measured)

    with ThreadPoolExecutor(max_workers=2) as workers:
        return dict(workers.map(recipe, roles))


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    for field in ("work", "reference", "previous", "candidate"):
        args.add_argument(field, type=Path)
    values = args.parse_args()
    tools = {k: getattr(values, k).resolve(strict=True) for k in ("reference", "previous", "candidate")}
    print(json.dumps(replay(values.work, tools), indent=2))
