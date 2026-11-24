"""Time whole native processes. The final version option avoids all input file reads."""
import hashlib
import json
import random
import statistics
import subprocess
import sys
import time
from pathlib import Path

WORDS = [
    ['--no-sort'],
    ['file', '--no-sort'],
    ['--set-rpath', 'x'],
    ['--print-os-abi', '--print-needed'],
]
VERSION = b'patchelf 0.19.3 interface target (Lean ELF editor 0.1.0)\n'


def measure(candidates):
    generator = random.Random(61)
    observations = []
    for count in (1, 1000, 5000):
        for words in WORDS:
            args = words * count + ['--version']
            times = {key: [] for key in candidates}
            for _ in range(7):
                order = list(candidates)
                generator.shuffle(order)
                for key in order:
                    start = time.perf_counter_ns()
                    result = subprocess.run([candidates[key], *args], capture_output=True)
                    duration = time.perf_counter_ns() - start
                    assert result.returncode == 0 and not result.stderr and result.stdout == VERSION
                    times[key].append(round(duration / 1_000_000, 3))
            medians = {key: statistics.median(samples) for key, samples in times.items()}
            observations.append(dict(repetitions=count, arguments=words, milliseconds=times, medians=medians))
    return observations


if __name__ == '__main__':
    destination, *executables = map(Path, sys.argv[1:])
    binaries = {hashlib.sha256(p.read_bytes()).hexdigest(): p.resolve() for p in executables}
    destination.write_text(json.dumps(measure(binaries), separators=(',', ':'))+'\n')
