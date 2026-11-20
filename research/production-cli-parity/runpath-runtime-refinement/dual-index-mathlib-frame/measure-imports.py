#!/usr/bin/env python3
"""Measure actual added loaded modules under an identical import-audit driver."""
import argparse,collections,hashlib,json,pathlib
p=argparse.ArgumentParser()
for name in ['mathlib','sdk','std-imports','mathlib-imports','out']:p.add_argument('--'+name,required=True,type=pathlib.Path)
a=p.parse_args();m=a.mathlib.resolve();roots=[m,*sorted((m/'.lake/packages').iterdir())];sdk=a.sdk.resolve();source_roots=[*roots,sdk/'src/lean/lake']
def names(file):return {l.split('\t')[1] for l in file.read_text().splitlines() if l.startswith('IMPORT\t')}
rows=[]
for name in sorted(names(a.mathlib_imports)-names(a.std_imports)):
 rel=name.replace('.','/');f=next(r/(rel+'.lean') for r in source_roots if (r/(rel+'.lean')).is_file());b=f.read_bytes();lines=b.decode().splitlines()
 artifact=next(r/(rel+'.olean') for r in [*(x/'.lake/build/lib/lean' for x in roots),sdk/'lib/lean'] if (r/(rel+'.olean')).is_file())
 rows.append(dict(module=name,path=str(f.relative_to(m)) if f.is_relative_to(m) else 'SDK/lake/'+str(f.relative_to(source_roots[-1])),sha256=hashlib.sha256(b).hexdigest(),artifact_sha256=hashlib.sha256(artifact.read_bytes()).hexdigest(),physical=len(lines),nonblank=sum(bool(l.strip()) for l in lines)))
r=dict(method='Difference of actual loaded moduleNames with identical Lean audit import in both environments; includes elaboration imports; source totals are not executable size',added_modules=len(rows),physical=sum(r['physical'] for r in rows),nonblank=sum(r['nonblank'] for r in rows),namespaces=dict(collections.Counter(r['module'].split('.')[0] for r in rows)),rows=rows)
a.out.write_text(json.dumps(r,indent=2)+'\n');print({k:v for k,v in r.items() if k!='rows'})
