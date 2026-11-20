"""Replay the source law against a pinned SONAME production tree and its Lean SDK."""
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
lib = a.production/'lean/.lake/build/lib/lean'
cli = a.production/'lean/.lake/packages/Cli/.lake/build/lib/lean'
binaries = {
    'cce725c43eee49df94334af6e4cbfd08a6ac00fe': '6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685',
    'f233c0b6b995fbfb63b0361d1814db236a038550': '0cc7c95433e01cdbc5a50990e5a7af2adec57e1b79cf78fac3f42440dd6f4827',
}
source = subprocess.check_output(['git','-C',a.production,'rev-parse','HEAD'],text=True).strip()
if source not in binaries:
    ap.error("unsupported production revision")
lean = a.sdk/'bin/lean'
sha = lambda b: hashlib.sha256(b).hexdigest()
controls = json.loads((packet/'controls.json').read_text())
for label in ("arm", "s390x"):
    source_file = getattr(a, label)
    if sha(source_file.read_bytes()) != controls[label]["source"]:
        ap.error(f"--{label} requires the original library with SHA-256 {controls[label]['source']}")
editor = a.production/'lean/.lake/build/bin/patchelf'
if sha(editor.read_bytes()) != binaries[source]:
    ap.error("the executable differs from the frozen production build")
a.out.mkdir()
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
for label, case in controls.items():
    src, dst = a.out/(label+' input.so'), a.out/(label+' output.so')
    data = bytearray(getattr(a,case['base']).read_bytes()[:case['length']])
    data.extend(bytes(case['length']-len(data)))
    for off, value in case['changes']:
        patch = bytes.fromhex(value)
        data[off:off+len(patch)] = patch
    assert sha(data) == case['source']
    src.write_bytes(data)
    subprocess.run([editor,'--set-soname',case['request'],
                    '--output',dst,src],check=True)
    assert sha(dst.read_bytes()) == case['output'] and sha(src.read_bytes()) == case['source']
    rows.append('\t'.join(map(str,(label,src,case['extent'],case['request'],dst))))
cases = a.out/'cases.tsv'
cases.write_text('\n'.join(rows)+'\n')
result = subprocess.check_output([lean,packet/'Eval.lean'],cwd=a.out,env=dict(env,SONAME_CASES=str(cases)),text=True)
assert result == (packet/'expected.tsv').read_text(), result
print(result, end='')
