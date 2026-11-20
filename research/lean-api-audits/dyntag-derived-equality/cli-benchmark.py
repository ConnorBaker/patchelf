"""Time the same two production CLIs; verify each read and every materialized edit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

p = argparse.ArgumentParser(description=__doc__)
for name in ("original", "derived", "fixture", "json"):
    p.add_argument("--"+name, type=Path, required=True)
p.add_argument("--sham", action="store_true", help="Use the original binary for both labels")
p.add_argument("--cpu", type=int, required=True)
args = p.parse_args()
os.sched_setaffinity(0, {args.cpu})
bins = {k: getattr(args, k).resolve() for k in ("original", "derived")}
if args.sham:
    bins["derived"] = bins["original"]
src = args.fixture.resolve()
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
expected = subprocess.check_output([bins["original"], "--print-needed", src])
rpath = subprocess.check_output([bins["original"], "--print-rpath", src]).rstrip(b"\n")
native = subprocess.check_output([src, "--version"])
assert len(expected.splitlines()) == 62
assert sha(src) == "bb9810a5f8ac07411aea5da2a1418b9cd5ca7f6b3f20696fa2870df8ee363665"
assert rpath == b"/usr/lib/aarch64-linux-gnu/samba"
expected_hash = "f56424025dcefac3f8c50cff16f334aab93b283ce908ddb7d42259b936c9b347"
raw = []
with tempfile.TemporaryDirectory() as temp:
    output = Path(temp)/"net"
    def run(kind, variant, pair):
        output.unlink(missing_ok=True)
        cmd = ([bins[variant], "--print-needed", *([src]*8)] if kind == "read8" else
               [bins[variant], "--add-rpath", "$ORIGIN", "--output", output, src])
        start = time.perf_counter_ns()
        with tempfile.TemporaryFile() as stdout:
            proc = subprocess.Popen(cmd, stdout=stdout)
            _, status, usage = os.wait4(proc.pid, 0)
            elapsed = time.perf_counter_ns()-start
            proc.returncode = os.waitstatus_to_exitcode(status)
            assert proc.returncode == 0
            stdout.seek(0)
            assert stdout.read() == (expected*8 if kind == "read8" else b"")
        if kind == "edit":
            assert sha(output) == expected_hash
            if pair < 0:
                assert subprocess.check_output([bins[variant], "--print-rpath", output]) == rpath+b":$ORIGIN\n"
                assert subprocess.check_output([bins[variant], "--print-needed", output]) == expected
                assert subprocess.check_output([output, "--version"]) == native
        if pair >= 0:
            raw.append(dict(pair=pair, kind=kind, variant=variant, wall_ms=elapsed/1e6,
                            child_user_ms=usage.ru_utime*1000, child_sys_ms=usage.ru_stime*1000,
                            involuntary_switches=usage.ru_nivcsw))
    for kind in ("read8", "edit"):
        for variant in bins:
            run(kind, variant, -1)
    for pair in range(24):
        variants = ("derived", "original") if pair % 2 else ("original", "derived")
        for kind in (("read8", "edit") if pair % 4 < 2 else ("edit", "read8")):
            for variant in variants:
                run(kind, variant, pair)
summary = {}
for kind in ("read8", "edit"):
    rows = [x for x in raw if x["kind"] == kind]
    groups = {k: [x for x in rows if x["variant"] == k] for k in bins}
    cpu = lambda x: x["child_user_ms"]+x["child_sys_ms"]
    metrics = {}
    for label, f in [("wall", lambda x: x["wall_ms"]), ("child_cpu", cpu)]:
        ratios = [f(b)/f(a) for a, b in zip(groups["original"], groups["derived"])]
        rng = random.Random(14376)
        boots = sorted(statistics.median(rng.choices(ratios,k=len(ratios))) for _ in range(3000))
        metrics[label] = dict(original_ms=statistics.median(map(f,groups["original"])),
                              derived_ms=statistics.median(map(f,groups["derived"])),
                              paired_median_ratio=statistics.median(ratios),
                              paired_bootstrap_interval=[boots[75],boots[2924]])
    summary[kind] = metrics
report = dict(cpu=args.cpu, observed_load=os.getloadavg(), original_source="b9cad279e855ea25c78431b77dda203ff3090a35",
              derived_source=("b9cad279e855ea25c78431b77dda203ff3090a35" if args.sham else "74ceefd79c8c81e2f95967e37b4f64eca188db3d"), binaries={k:sha(v) for k,v in bins.items()},
              fixture_sha256=sha(src), edited_sha256=expected_hash, needed_sha256=hashlib.sha256(expected).hexdigest(),
              version=native.decode().strip(), old_rpath=rpath.decode(), raw=raw, summary=summary)
args.json.write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(summary, indent=2))
