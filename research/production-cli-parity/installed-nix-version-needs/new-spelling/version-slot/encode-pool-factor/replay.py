#!/usr/bin/env python3
"""Fresh additive proofs against an explicitly supplied coherent production build."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, tempfile
p = argparse.ArgumentParser()
p.add_argument('--lean', required=True)
p.add_argument('--production', required=True, type=pathlib.Path, help='9e lean source/build directory')
p.add_argument('--output', required=True, type=pathlib.Path)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
prod = a.production.resolve()
lib = prod / '.lake/build/lib/lean'
cli = prod / '.lake/packages/Cli/.lake/build/lib/lean'
receipt = json.loads((here / 'receipt.json').read_text())
a.output.mkdir(parents=True, exist_ok=False)
work = a.output.resolve()
for name, facts in receipt['sources'].items():
    data = (here / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == facts['sha256'], name
    (work / name).write_bytes(data)
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(map(str, [work, lib, cli]))
for name in ['Factor', 'RewriteFrame', 'RewriteSpan', 'Bridge', 'Audit', 'Controls']:
    run = subprocess.run([a.lean, '-DwarningAsError=true', '-o', str(work / (name+'.olean')),
                          str(work / (name+'.lean'))], cwd=work, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / (name+'.log')).write_bytes(run.stdout)
    assert run.returncode == 0, name
# Actual compiler direct imports, recursively, including public meta imports.
queue = [work / 'Bridge.lean']
seen = set()
project = {}
external = {}
while queue:
    source = queue.pop()
    if source in seen:
        continue
    seen.add(source)
    deps = subprocess.check_output([a.lean, '--deps', str(source)], cwd=work, env=env, text=True)
    for line in deps.splitlines():
        artifact = pathlib.Path(line)
        if not artifact.is_absolute():
            artifact = work / artifact
        try:
            rel = artifact.relative_to(lib)
        except ValueError:
            try:
                rel = artifact.relative_to(cli)
            except ValueError:
                continue
            external[str(rel)] = hashlib.sha256(artifact.read_bytes()).hexdigest()
            continue
        parent_source = prod / rel.with_suffix('.lean')
        assert parent_source.is_file(), str(parent_source)
        if str(rel) in project:
            continue
        data = parent_source.read_bytes()
        expected = subprocess.check_output(['git', '-C', str(prod), 'show',
                    receipt['production']+':lean/'+str(rel.with_suffix('.lean'))])
        assert data == expected, str(parent_source)
        facets = {}
        for suffix in ['', '.private', '.server']:
            facet = pathlib.Path(str(artifact)+suffix)
            if facet.is_file():
                facets[suffix or '.olean'] = hashlib.sha256(facet.read_bytes()).hexdigest()
        project[str(rel)] = dict(source_sha256=hashlib.sha256(data).hexdigest(),
                                physical=len(data.splitlines()),
                                nonblank=sum(bool(x.strip()) for x in data.splitlines()), facets=facets)
        queue.append(parent_source)
    if source.parent == work:
        for dep in deps.splitlines():
            local = pathlib.Path(dep).name
            if (work/local).is_file() and (work/pathlib.Path(local).with_suffix('.lean')).is_file():
                queue.append(work/pathlib.Path(local).with_suffix('.lean'))
report = dict(production=receipt['production'], production_sources=project, external_facets=external,
              production_modules=len(project), physical=sum(x['physical'] for x in project.values()),
              nonblank=sum(x['nonblank'] for x in project.values()),
              scope='Fresh additive proof leaves; inherited production artifacts hashed, not rebuilt or ancestry recertified')
(work / 'report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['production_sources','external_facets']}))
