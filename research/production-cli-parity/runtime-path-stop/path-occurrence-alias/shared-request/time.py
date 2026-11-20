"""Matched warm editor processes on a real duplicate DYNAMIC input."""
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

old, new, source, dest = map(Path,sys.argv[1:])
for value in ('$ORIGIN/new', '/'+90*'x'):
    times = {str(editor): [] for editor in (old,new)}
    for i in range(22):
        for editor in ((old,new) if i%2==0 else (new,old)):
            start = perf_counter_ns()
            subprocess.run([editor,'--set-rpath',value,'--output',dest,source],
                           capture_output=True, check=True)
            if i>=2:
                times[str(editor)].append(perf_counter_ns()-start)
    print(json.dumps({'request':value,'nanoseconds':list(times.values()),
                      'medians':[median(vals) for vals in times.values()]}))
