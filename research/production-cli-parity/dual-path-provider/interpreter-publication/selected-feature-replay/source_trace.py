"""Compare previous compiler-bound proof imports with the native product source manifest."""
import gzip
import json
from pathlib import Path
import subprocess
import sys

BASE = "research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add"
NATIVE = "research/production-cli-parity/dual-path-provider/interpreter-publication/bindings.json.gz"
GRAPHS = [
    ("ff7e787b2b8b5011e8f0079e9ca17983d10589e7", "registered-batch/on-912e9c71/chain.gz",
     ["UsefulAdd", "ReissuePublic", "FixedChain", "BaseRead", "Registration", "Winner", "Patchelf.Elf.OrderedAdd"]),
    ("1601a8dccb859fcb8655a08ed768c755a23c00bb", "reissue/ordered-cursor/replacement/on-cee/shared-dispatch/on-912/joint.gz",
     ["DirectPublication", "BalancedPublication", "DirectSource", "BalancedEffect", "Patchelf.Elf.DirectRemoval"]),
    ("3f1a9cb6bd0600ff2b64cca7a510d1569a5281c3", "reissue/suffix-replacement/joint-index/on-912e/bindings.gz",
     ["SlotPackage", "ProjectChangedFile", "ProjectFile", "SlotEffect", "ScheduleEq", "SuffixRead", "Patchelf.Elf.NeededReplacement"])
]


def read(commit, path):
    return json.loads(gzip.decompress(subprocess.check_output(["git", "show", f"{commit}:{path}"])))


native = read("31611e82797cc8e5b5f6a8c451cc0e2475877fd1", NATIVE)
result = {}
for pin, path, roots in GRAPHS:
    graph = read(pin, BASE+"/"+path)
    def trace(name):
        seen = set()
        stack = [name]
        while stack:
            key = stack.pop()
            if key not in seen:
                seen.add(key)
                stack.extend(graph[key]["direct"])
        return seen
    changed = {k for k, v in graph.items() if "lean/"+k.replace(".", "/")+".lean" in native["sources"] and
               v["source"] != native["sources"]["lean/"+k.replace(".", "/")+".lean"]}
    roots.extend(k for k in graph if not k.startswith(("Cli.", "Patchelf.")) and not (trace(k) & changed) and k not in roots)
    for k in roots:
        dependencies = trace(k)
        result[k] = dict(graph=path, receipt=pin, reached=len(dependencies), changed=sorted(changed & dependencies))
Path(sys.argv[1]).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
