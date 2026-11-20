import argparse,pathlib,subprocess,os,hashlib,json
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--imports',required=True);p.add_argument('--production-source',required=True);p.add_argument('--cli-source',required=True);p.add_argument('--cli-imports',required=True);p.add_argument('--out',required=True);p.add_argument('--root',default='PublicNeeded');p.add_argument('--seed');a=p.parse_args()
imp=pathlib.Path(a.imports).resolve();prod=pathlib.Path(a.production_source).resolve();cli=pathlib.Path(a.cli_source).resolve();clii=pathlib.Path(a.cli_imports).resolve();env={**os.environ,'LEAN_PATH':str(imp)+':'+str(clii)}
queue=[a.root];nodes=json.loads(pathlib.Path(a.seed).read_text())['nodes'] if a.seed else {};std=set()
while queue:
 m=queue.pop()
 if m in nodes:continue
 rel=pathlib.Path(m+'.lean');src=imp/rel;owner='research'
 if not src.exists():src=prod/rel;owner='production'
 if not src.exists():src=cli/rel;owner='external-Cli'
 if not src.exists():raise RuntimeError('missing source '+m)
 r=subprocess.run([a.lean,'--deps',str(src)],cwd=src.parent,env=env,capture_output=True,text=True)
 if r.returncode:raise RuntimeError(r.stdout+r.stderr)
 deps=[]
 for line in r.stdout.splitlines():
  path=pathlib.Path(line).resolve();name=None
  for root in [imp,clii]:
   if path.is_relative_to(root):name=str(path.relative_to(root).with_suffix(''));break
  if name is None:std.add(path.name);continue
  deps.append(name);queue.append(name)
 b=src.read_bytes();lines=b.decode().splitlines();artifact=imp/pathlib.Path(m+'.olean')
 if not artifact.exists():artifact=clii/pathlib.Path(m+'.olean')
 nodes[m]=dict(owner=owner,source_sha256=hashlib.sha256(b).hexdigest(),artifact_sha256=hashlib.sha256(artifact.read_bytes()).hexdigest(),physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines),deps=deps)
counts={}
for owner in ['production','research','external-Cli']:
 rows=[x for x in nodes.values() if x['owner']==owner];counts[owner]=dict(modules=len(rows),physical=sum(x['physical'] for x in rows),nonblank=sum(x['nonblank'] for x in rows))
pathlib.Path(a.out).write_text(json.dumps(dict(root=a.root,counts=counts,nodes=nodes,standard_library_not_charged=sorted(std)),indent=2)+'\n');print(json.dumps(counts))
