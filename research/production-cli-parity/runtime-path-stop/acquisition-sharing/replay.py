#!/usr/bin/env python3
"""Bounded source-equality replay; no native or SDK build."""
import argparse,gzip,hashlib,json,os,pathlib,signal,subprocess,time
p=argparse.ArgumentParser();p.add_argument('--lean',type=pathlib.Path,required=True);p.add_argument('--parent',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--fixtures',type=pathlib.Path);p.add_argument('--native',type=pathlib.Path);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;cost=json.loads(gzip.decompress((here/'source-cost.json.gz').read_bytes()));summary=json.loads((here/'summary.json').read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if a.out.exists():raise SystemExit('--out must not exist')
a.out.mkdir(parents=True);a.out=a.out.resolve();a.parent=a.parent.resolve();a.lean=a.lean.resolve()
for name,r in cost['tracked_files'].items():
 if sha(a.parent/name.removeprefix('lean/'))!=r['old_sha256']:raise SystemExit('original source differs: '+name)
root=a.out/'repo';source=root/'lean';imports=a.out/'imports';source.mkdir(parents=True);imports.mkdir();(root/'version').write_bytes((a.parent.parent/'version').read_bytes());parent=a.parent/'.lake/build/lib/lean';cli=a.parent/'.lake/packages/Cli/.lake/build/lib/lean'
for f in parent.rglob('*'):
 if f.is_file():
  q=imports/f.relative_to(parent);q.parent.mkdir(parents=True,exist_ok=True);q.symlink_to(f.resolve())
changed=['Patchelf.Elf.PathDynamicAdvance','Patchelf.CLI.Flags']
for name in changed:
 rel=pathlib.Path(*name.split('.')).with_suffix('.lean');q=source/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes((a.parent/rel).read_bytes())
subprocess.run(['patch','--silent','-p1','-i',str(here/'candidate.patch')],cwd=root,check=True)
for f in (here/'sources').glob('*.lean'):(source/f.name).write_bytes(f.read_bytes())
for name in changed+['Patchelf.Main']:
 for ext in ['.olean','.olean.private','.olean.server','.ir','.ilean']:
  f=imports/pathlib.Path(*name.split('.')).with_suffix(ext)
  if f.exists()or f.is_symlink():f.unlink()
env={k:os.environ[k]for k in ('PATH','LC_ALL')if k in os.environ};env['LEAN_PATH']=str(imports)+os.pathsep+str(cli)
def command(cmd,timeout=55):
 start=time.monotonic();proc=subprocess.Popen(cmd,cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
 try:out,err=proc.communicate(timeout=timeout)
 except BaseException:
  os.killpg(proc.pid,signal.SIGKILL);proc.communicate();raise
 return {'exit':proc.returncode,'stdout':out,'stderr':err,'seconds':time.monotonic()-start}
records=[]
for name in changed+['CachedAdvance','OriginalAdvance','CallerExact','Audit']:
 rel=pathlib.Path(*name.split('.'));src=source/rel.with_suffix('.lean');obj=imports/rel.with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
 deps=command([str(a.lean),'--deps',str(src)]);assert deps['exit']==0,deps
 bindings=[]
 for line in deps['stdout'].splitlines():
  f=pathlib.Path(line)
  if f.is_file():
   for facet in [f]+[f.with_suffix(ext)for ext in ('.olean.private','.olean.server','.ir')]:
    if facet.is_file():bindings.append({'name':str(facet.relative_to(imports))if facet.is_relative_to(imports)else str(facet).split('/lib/lean/')[-1],'sha256':sha(facet)})
 r=command([str(a.lean),'-j1','-DwarningAsError=true','-o',str(obj),str(src)]);r.update(module=name,source_sha256=sha(src),bindings=bindings);records.append(r)
 (a.out/'compile.json').write_text(json.dumps(records,indent=2)+'\n')
 if r['exit']:raise SystemExit(r['stdout']+r['stderr'])
 if name=='Audit'and'sorryAx'in r['stdout']:raise SystemExit('unexpected sorry axiom')
normal=command([str(a.lean),'--run',str(source/'Normal.lean'),'--version']);assert normal['exit']==0,normal
controls={}
if a.fixtures:
 if not a.native or sha(a.native)!='6c513a698ceea53d63872cee1f8a095fc6c0c5ad62fb58ceaa8f3b0b750f8606':raise SystemExit('supply original pinned --native')
 fixtures=json.loads(a.fixtures.read_text());runs=a.out/'runs';runs.mkdir()
 for name,path in fixtures.items():
  src=pathlib.Path(path).resolve();expected=summary['normal_controls'][name]['input_sha256'];assert sha(src)==expected
  variants={}
  for tag in ['new','native']:
   dst=runs/(name+'-'+tag);cmd=([str(a.lean),'--run',str(source/'Normal.lean')]if tag=='new'else[str(a.native.resolve())])+['--remove-rpath','--output',str(dst),str(src)]
   r=command(cmd);r['output_sha256']=sha(dst)if dst.exists()else None;variants[tag]=r;assert sha(src)==expected
  assert all(variants['new'][k]==variants['native'][k]for k in ['exit','stdout','stderr','output_sha256']);controls[name]=variants
(a.out/'report.json').write_text(json.dumps({'scope':'Fresh two changed modules plus proof comparisons against supplied consistent original parent; no native build or new full transitive-parent audit.','normal_version':normal,'controls':controls,'compiled':len(records)},indent=2)+'\n');print(a.out/'report.json')
