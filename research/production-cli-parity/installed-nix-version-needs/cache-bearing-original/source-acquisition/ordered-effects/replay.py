#!/usr/bin/env python3
"""Rebuild the frozen ordered cache-only transport and actual publication caller."""
import argparse, hashlib, json, os, pathlib, subprocess, tempfile
P = pathlib.Path(__file__).resolve().parent
r = json.loads((P / 'receipt.json').read_text())
a = argparse.ArgumentParser(description=__doc__)
a.add_argument('--sdk', required=True, type=pathlib.Path)
a.add_argument('--imports', required=True, help='Ordered, colon-separated original parent olean roots')
a.add_argument('--out', type=pathlib.Path)
a.add_argument('--cli', type=pathlib.Path)
a.add_argument('--lib', type=pathlib.Path)
a.add_argument('--order', type=pathlib.Path, help='Original CLI input for projected-order negatives')
a = a.parse_args()
out = a.out or pathlib.Path(tempfile.mkdtemp(prefix='source-acquisition-'))
out.mkdir(parents=True, exist_ok=True)
roots = [out] + [pathlib.Path(x) for x in a.imports.split(os.pathsep)] + [a.sdk / 'lib/lean']
env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, roots)), 'PATH': str(a.sdk/'bin')+os.pathsep+os.environ['PATH']}
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(argv, name):
    p = subprocess.run(list(map(str, argv)), cwd=out, env=env, text=True, capture_output=True)
    (out/(name+'.log')).write_text(p.stdout+p.stderr)
    if p.returncode: raise RuntimeError(f'{name} failed: {out/(name+".log")}')
    return p.stdout
assert sha(a.sdk/'bin/lean') == r['leanSha256'], 'compiler differs'
for row in r['sources']:
    n = row['module']
    if 'sourceGit' in row:
        ref = row['sourceGit']
        data = subprocess.check_output(['git', '-C', str(P), 'show', ref['commit']+':'+ref['path']])
    else:
        data = (P/row['sourceRelative']).read_bytes()
    assert hashlib.sha256(data).hexdigest() == row['sourceSha256'], f'{n} source differs'
    for dep in row['directImports']:
        path = next((base/dep['modulePath'] for base in roots if (base/dep['modulePath']).is_file()), None)
        assert path and sha(path) == dep['sha256'], f'{n} parent binding differs: {dep["modulePath"]}'
    local = out/(n+'.lean'); local.write_bytes(data)
    run([a.sdk/'bin/lean', '-DwarningAsError=true', '-o', out/(n+'.olean'), local.name], n)
    assert sha(out/(n+'.olean')) == row['oleanSha256'], f'{n} fresh artifact differs'
for kernel in r['kernelModules']:
    run([a.sdk/'bin/leanchecker', kernel], 'kernel-'+kernel)
controls = []
for name in ('cli', 'lib'):
    src = getattr(a, name)
    if src:
        expected = next(c for c in r['controls'] if c['name'] == name)
        assert sha(src) == expected['sha256'], f'{name} input differs'
        text = run([a.sdk/'bin/lean', '--run', 'CrossAcquireMain.lean', src], name+'-source')
        assert text == expected['stdout'], f'{name} observations differ'
        controls.append({'input':str(src),'sha256':sha(src),'stdout':text})
if a.order:
    expected = r['orderDiagnostic']
    assert sha(a.order) == expected['inputSha256'], 'order input differs'
    text = run([a.sdk/'bin/lean', '--run', 'CrossOrderMain.lean', a.order], 'order')
    assert text == expected['stdout'], 'ordered occurrence negatives differ'
(out/'result.json').write_text(json.dumps({'scope':r['scope'],'freshModules':len(r['sources']),'kernelExit':0,'controls':controls},indent=2)+'\n')
print(out/'result.json')
