#!/usr/bin/env python3
"""Replay only the frozen comparison leaves against an established e368 parent."""
import argparse, gzip, hashlib, json, os, pathlib, subprocess, tarfile
p=argparse.ArgumentParser();p.add_argument('--lean',type=pathlib.Path,required=True);p.add_argument('--parent',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;manifest=json.loads((here/'manifest.json').read_text())
if a.out.exists():raise SystemExit('--out must be a fresh directory')
a.out.mkdir(parents=True)
with tarfile.open(here/'sources.tar.gz','r:gz') as t:
 for member in t.getmembers():
  if member.name not in manifest['files']:raise SystemExit('unlisted archive member')
  data=t.extractfile(member).read()
  if hashlib.sha256(data).hexdigest()!=manifest['files'][member.name]['sha256']:raise SystemExit('source digest mismatch')
  target=a.out/'source'/member.name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
# Check the entire pinned project-source inventory, rather than only direct roots.
for name,rec in manifest['source_import_inventory'].items():
 if rec['origin'].startswith('parent/'):
  src=a.parent/rec['origin'][7:]
  if hashlib.sha256(src.read_bytes()).hexdigest()!=rec['sha256']:raise SystemExit('parent source mismatch: '+name)
parent=a.parent/'.lake/build/lib/lean';cli=a.parent/'.lake/packages/Cli/.lake/build/lib/lean'
reports=[]
def trial(label,modules):
 stage=a.out/label;stage.mkdir()
 # Lean resolves a project namespace in the first directory containing it.
 # Mirror every immutable parent facet, then unlink all outputs being rebuilt.
 for facet in parent.rglob('*'):
  if facet.is_file():
   link=stage/facet.relative_to(parent);link.parent.mkdir(parents=True,exist_ok=True);link.symlink_to(facet.resolve())
 env={k:os.environ[k] for k in ('PATH','LC_ALL') if k in os.environ}
 env['LEAN_PATH']=os.pathsep.join(map(str,(stage,parent,cli)))
 for module,source in modules:
  rel=pathlib.Path(*module.split('.'));src=stage/rel.with_suffix('.lean');src.parent.mkdir(parents=True,exist_ok=True)
  src.write_bytes((a.out/'source'/source).read_bytes());obj=src.with_suffix('.olean');log=src.with_suffix('.log')
  for suffix in ('.olean','.olean.private','.olean.server','.ir','.ilean'):
   output=src.with_suffix(suffix)
   if output.exists() or output.is_symlink():output.unlink()
  cmd=[str(a.lean.resolve()),'-j1','-DwarningAsError=true','-o',str(obj.resolve()),str(src.resolve())]
  with log.open('w') as f:r=subprocess.run(cmd,cwd=stage,env=env,stdout=f,stderr=subprocess.STDOUT)
  reports.append({'module':module,'variant':label,'source':hashlib.sha256(src.read_bytes()).hexdigest(),'exit':r.returncode,'log':str(log.relative_to(a.out))})
  if r.returncode:raise SystemExit('compile failed: '+str(log))
trial('conditional',[(n,'auxiliary/'+n+'.lean') for n in ['OriginalFields','Ordered','WordEquality']]+[
 ('Patchelf.Elf.ClassViewFrame','auxiliary/Patchelf/Elf/ClassViewFrame.lean'),
 ('CapacityHeaderSource','auxiliary/CapacityHeaderSource.lean')]+[(n,'conditional/'+n+'.lean') for n in [
 'HeaderSourceDetail','TablesSource','ViewTableResize','SectionFieldRead','StoredCapacityTransport',
 'IdentifyPrefix','SourceTableRoots','SectionCell64','UniqueIndexSource']])
trial('indexed',[('TablesAt','indexed/TablesAt.lean')])
trial('decoder',[('Patchelf.Elf.ClassView','decoder/Patchelf/Elf/ClassView.lean'),('DecodeSectionExact','decoder/DecodeSectionExact.lean')])
(a.out/'report.json').write_text(json.dumps({'scope':'Fresh comparison components only; supplied parent artifacts must already have consistent original bindings. No native build or public capacity Useful claim.','records':reports},indent=2)+'\n')
print(a.out/'report.json')
