import hashlib
import json
import os
import random
import resource
import statistics
import subprocess
import sys
import time
from pathlib import Path

d = Path(sys.argv[1])
bins = (
    d / "base/editor/.lake/build/bin/patchelf",
    d / "classifier",
    d / "proposed/editor/.lake/build/bin/patchelf",
    d / "width/editor/.lake/build/bin/patchelf",
)
pkg = d / "package"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def cpus():
    return {
        int(s[0][3:]): tuple(map(int, s[1:9]))
        for line in open("/proc/stat")
        if (s := line.split())[0][3:].isdigit()
    }


a = cpus()
time.sleep(1)
b = cpus()


def use(i):
    t = [b[i][j] - a[i][j] for j in range(8)]
    return sum(t) / max(1, t[3])


core = min(os.sched_getaffinity(0), key=use)
os.sched_setaffinity(0, {core})
out = {"cpu_affinity": core}
seed = random.Random(99481)


def ut():
    s = resource.getrusage(resource.RUSAGE_CHILDREN)
    return s.ru_utime + s.ru_stime


lib = Path(subprocess.check_output(["c++", "-print-file-name=libstdc++.so.6"]).decode().strip()).resolve()
for name, src, flags in [
    ("libstdc++ SET", lib, ["--set-rpath", "$ORIGIN/relocation-study"]),
    ("no relocation SET", pkg / "new/libreplacement-long.so", ["--set-rpath", "$ORIGIN"]),
    ("libstdc++ print", lib, ["--print-needed"]),
]:
    samples = {n: [] for n in ["original", "classifier", "map", "width"]}
    expect = set()
    for i in range(12):
        order = list(enumerate(samples))
        seed.shuffle(order)
        for n, label in order:
            target = d / "target-cpu"
            target.write_bytes(b"SENTINEL")
            t = ut()
            p = subprocess.run(
                [bins[n], *flags, *(["--output", target] if "--set-rpath" in flags else []), src],
                capture_output=True,
            )
            end = ut()
            assert p.returncode == 0, p.stderr
            if i:
                samples[label].append(round(1e6 * (end - t)))
            expect.add((p.stdout, p.stderr, digest(target)))
    assert len(expect) == 1
    out[name] = {
        "input": digest(src),
        "samples_us": samples,
        "medians_us": {k: statistics.median(v) for k, v in samples.items()},
    }
    print(name, out[name]["medians_us"], flush=True)
(d / "cpu.json").write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")
