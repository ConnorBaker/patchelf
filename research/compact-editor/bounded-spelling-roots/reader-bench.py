"""Compare source and staged role readers in one native executable on the versioned DSO."""
import argparse
import hashlib
import os
from pathlib import Path
import random
import resource
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "theory/tests"))
from needed_version import build

WORDS = ("old", "shared", "throughView", "oldView", "newView")
FILES = ("oldFile", "newFile", "oldStage", "newStage", "oldDouble", "newDouble", "oldDoubleV", "newDoubleV")
TRUNCATED = ("badOld", "badNew")
MODES = WORDS + FILES + TRUNCATED


def benchmark(work, rounds):
    source = build(work)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    print(f"{source.stat().st_size} bytes  {digest}", flush=True)
    lean = HERE / "BoundedReaders.lean"
    subprocess.run(["lake", "-d", "theory", "env", "lean", "-R", HERE, lean, "-c", work / "reader.c"], cwd=ROOT, check=True)
    subprocess.run(["leanc", "-O3", "-DNDEBUG", "-c", work / "reader.c", "-o", work / "reader.o"], check=True)
    args = (ROOT / "theory/.lake/build/bin/patchelf-theory.rsp").read_text().splitlines()
    assert "ReplacementCmd.c.o" in args[0], "expected the ordinary command's linker response file"
    response = work / "reader.rsp"
    response.write_text("\n".join([f'"{work}/reader.o"', *args[1:]]))
    exe = work / "reader"
    subprocess.run(["leanc", "-o", exe, "@" + str(response)], check=True)

    times = {mode: [] for mode in MODES}
    for trial in range(rounds):
        order = list(MODES)
        random.Random(trial).shuffle(order)
        for mode in order:
            count = 1250 if mode in FILES else 250000
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            label, result, _ = subprocess.check_output([exe, mode, source, str(count)], text=True).split()
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            expected = 4 * count if mode in FILES else (0 if mode in TRUNCATED else count)
            assert (label, int(result)) == (mode, expected), (mode, result, expected)
            times[mode].append(1000 * (after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime))
    for mode, samples in times.items():
        print(f"{mode:12} {statistics.median(samples):7.2f} ms CPU  [{min(samples):.2f}, {max(samples):.2f}]")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--rounds", type=int, default=7)
    args = parser.parse_args()
    os.sched_setaffinity(0, {args.cpu})
    with TemporaryDirectory(prefix="patchelf-bounded-readers-") as directory:
        benchmark(Path(directory), args.rounds)
