"""Count actual project compilation dependencies, including meta imports, using lean --deps.

Catalogue JSON: {module: {source: path, artifact: path}}. SDK and explicit external-root artifacts are
recorded separately and never charged as project source. No project compilation.
"""
import argparse,hashlib,json,os,pathlib,re,subprocess
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',type=pathlib.Path,required=True);p.add_argument('--catalogue',type=pathlib.Path,required=True)
p.add_argument('--external-root',action='append',type=pathlib.Path,default=[]);p.add_argument('--root',action='append',required=True);p.add_argument('--imports',action='append',type=pathlib.Path,required=True)
p.add_argument('--cwd',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
cat=json.loads(a.catalogue.read_text());sdk=a.lean.resolve().parent.parent
by_artifact={str(pathlib.Path(v['artifact']).resolve()):m for m,v in cat.items() if pathlib.Path(v['artifact']).is_file()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict({k:os.environ[k] for k in ('HOME','PATH')},LEAN_PATH=os.pathsep.join(str(x.resolve()) for x in a.imports))
records={}
def visit(m):
 if m in records:return
 source=pathlib.Path(cat[m]['source']).resolve();text=source.read_text();lines=text.splitlines()
 # This is only an explanatory edge label. Compiler output selects every edge;
 # an unrecognised form is kept and labelled unknown, never silently excluded.
 labels={}
 for line in lines:
  h=re.match(r'\s*((?:(?:public|meta)\s+)*)import\s+([\w.]+)',line.split('--',1)[0])
  if h:labels[h.group(2)]='meta' if 'meta' in h.group(1).split() else 'ordinary'
 cmd=[str(a.lean.resolve()),'--deps',str(source)]
 r=subprocess.run(cmd,cwd=a.cwd,env=env,capture_output=True,text=True)
 (a.out/(m+'.deps.log')).write_text(r.stdout+r.stderr);r.check_returncode()
 deps=[];external=[]
 for line in r.stdout.splitlines():
  path=pathlib.Path(line);path=path if path.is_absolute() else a.cwd/path;path=path.resolve()
  if not path.is_file():raise SystemExit(f'nonexistent compiler dependency: {path}')
  if str(path) in by_artifact:
   d=by_artifact[str(path)];deps.append({'module':d,'kind':labels.get(d,'unknown'),'artifact':str(path),'sha256':sha(path)})
  elif sdk in path.parents or any(x.resolve() in path.parents for x in a.external_root):external.append({'artifact':str(path),'sha256':sha(path)})
  else:raise SystemExit(f'unregistered non-SDK compiler dependency: {path}')
 records[m]={'source':str(source),'source_sha256':sha(source),'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines),'command':cmd,'dependencies':deps,'external_dependencies':external}
 for d in deps:visit(d['module'])
for m in a.root:visit(m)
def closure(root,ordinary=False):
 seen=set()
 def go(m):
  if m in seen:return
  seen.add(m)
  for d in records[m]['dependencies']:
   if not ordinary or d['kind']!='meta':go(d['module'])
 go(root)
 return {'modules':len(seen),'physical':sum(records[m]['physical'] for m in seen),'nonblank':sum(records[m]['nonblank'] for m in seen),'members':sorted(seen)}
out={'selection':'actual compiler --deps, including meta imports','roots':{m:{'complete_compilation_source':closure(m),'ordinary_import_source':closure(m,True)} for m in a.root},'records':records,'limitations':['Source LOC includes proofs and elaboration code, not executable size.','Ordinary-import source is not a runtime/declaration-reachability measurement.','SDK and declared external-library dependencies are hashed separately, not charged as project source.']}
(a.out/'result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({m: {k:{n:v for n,v in r.items() if n!='members'} for k,r in rr.items()} for m,rr in out['roots'].items()},indent=2))
