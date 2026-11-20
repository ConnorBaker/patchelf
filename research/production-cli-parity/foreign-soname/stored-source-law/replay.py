"""Replay from an already built cce725c4 production tree and its pinned Lean SDK."""
import argparse
import hashlib
import json
import os
import subprocess
import tarfile
from pathlib import Path

packet = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
for key in ['production', 'sdk', 'arm', 's390x', 'out']:
    ap.add_argument('--'+key, type=lambda s: Path(s).resolve(), required=True)
a = ap.parse_args()
a.out.mkdir()
lib = a.production/'lean/.lake/build/lib/lean'
cli = a.production/'lean/.lake/packages/Cli/.lake/build/lib/lean'
assert subprocess.check_output(['git','-C',a.production,'rev-parse','HEAD'],text=True).startswith('cce725c4')
lean = a.sdk/'bin/lean'
sha = lambda b: hashlib.sha256(b).hexdigest()
manifest = json.loads((packet/'source-index.json').read_text())
archive = next(packet.parents[2].rglob('original-occurrence-success-136/sources.tar.gz'))
objs = a.out/'olean'
objs.mkdir()
for original in lib.rglob('*'):
    dst = objs/original.relative_to(lib)
    if original.is_dir(): dst.mkdir(exist_ok=True)
    else: dst.symlink_to(original)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(objs,cli))))
with tarfile.open(archive) as tar:
    for m, h in manifest.items():
        module = m+'.lean'
        local = packet/'sources'/module
        data = local.read_bytes() if local.exists() else tar.extractfile(module).read()
        assert sha(data) == h
        src, obj = a.out/module, objs/(m+'.olean')
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
        subprocess.run([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',obj,src],
                       cwd=a.out,env=env,check=True)
rows = []
for label, case in json.loads((packet/'controls.json').read_text()).items():
    src, dst = a.out/(label+' input.so'), a.out/(label+' output.so')
    data = bytearray(getattr(a,case['base']).read_bytes()[:case['length']])
    data.extend(bytes(case['length']-len(data)))
    for off, value in case['changes']:
        patch = bytes.fromhex(value)
        data[off:off+len(patch)] = patch
    assert sha(data) == case['source']
    src.write_bytes(data)
    subprocess.run([a.production/'lean/.lake/build/bin/patchelf','--set-soname',case['request'],
                    '--output',dst,src],check=True)
    assert sha(dst.read_bytes()) == case['output'] and sha(src.read_bytes()) == case['source']
    rows.append('\t'.join(map(str,(label,src,case['extent'],case['request'],dst))))
cases = a.out/'cases.tsv'
cases.write_text('\n'.join(rows)+'\n')
result = subprocess.check_output([lean,packet/'Eval.lean'],cwd=a.out,env=dict(env,SONAME_CASES=str(cases)),text=True)
assert result == (packet/'expected.tsv').read_text(), result
print(result, end='')
