"""Compare the d18 and e926 ordinary fitting results and rebuild the independent proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for opt in ('source', 'lean', 'before', 'after', 'cli-lib', 'out'):
    p.add_argument('--' + opt, required=True, type=Path)
a = p.parse_args()
here = Path(__file__).resolve().parent
work = a.out.resolve()
work.mkdir(parents=True)
imports = work / 'imports'
imports.mkdir()
data = a.source.read_bytes()
assert data.index(b'$ORIGIN/providers:/obsolete/suffix/VERS_1\0') == 2629
assert struct.unpack_from('<I', data, 0x728)[0] == 104
sources = []
for label, index in [('first', 104), ('last', 109), ('nul', 110), ('missing', 111)]:
    image = bytearray(data)
    struct.pack_into('<I', image, 0x728, index)
    src = work / (label + '.so')
    src.write_bytes(image)
    sources.append(src)

def run(lib, *args):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (imports, lib, a.cli_lib))))
    return subprocess.run([a.lean, *args], env=env, cwd=here, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout

audit = []
for m in ('Erasure', 'Compatibility', 'Request'):
    audit.append(run(a.after, '-DwarningAsError=true', '-o', imports / (m+'.olean'), m+'.lean').decode())
results = []
outputs = []
for name, lib in [('old', a.before), ('new', a.after)]:
    folder = work / name
    folder.mkdir()
    trace = run(lib, '--run', 'Probe.lean', folder, *sources)
    (work / (name+'.txt')).write_bytes(trace)
    results.append(trace)
    outputs.append({f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in folder.iterdir()})
assert results[0] == results[1] and outputs[0] == outputs[1]
for name in outputs[0]:
    assert (work / 'old' / name).read_bytes() == (work / 'new' / name).read_bytes()
path_free = results[0].replace(str(work).encode(), b'<work>')
out = {'input': hashlib.sha256(data).hexdigest(), 'pairs': 32, 'proof': audit,
       'normalized_trace': hashlib.sha256(path_free).hexdigest(), 'emitted_files': outputs[0]}
(work / 'result.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
