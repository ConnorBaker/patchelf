"""Check on Lean 4.29.1 with the matching compiled parent roots in LEAN_PATH."""
import gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=os.environ.get('MODE_REPOSITORY',here),text=True).strip())
nodes=json.loads(gzip.decompress((here/'graph.json.gz').read_bytes()))['nodes']
roots=[Path(x).resolve() for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]
sha=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 work=Path(tmp);src=work/'src';lib=work/'lib';src.mkdir();lib.mkdir()
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[lib,*roots])))
 def target(n,ext):return Path(*n.split('.')).with_suffix(ext)
 def artifact(n):
  rel=target(n,'.olean')
  return next(r/rel for r in [lib,*roots] if (r/rel).is_file())
 def deps(n):
  args=['lean','--deps',str(target(n,'.lean'))]
  lines=subprocess.check_output(args,cwd=src,env=env,text=True).splitlines()
  result={}
  for f in map(Path,lines):
   for root in [lib,*roots]:
    if f.is_relative_to(root):
     result['.'.join(f.relative_to(root).with_suffix('').parts)]=sha(f);break
  assert result==nodes[n]['direct'],n
 for n,x in nodes.items():
  direct=here/'source'/(n+'.lean')
  if direct.exists(): b=direct.read_bytes()
  elif n.startswith('Cli.'):
   vendor='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor/'
   b=gzip.decompress(subprocess.check_output(['git','show','b17aacb0a:'+vendor+n+'.lean.gz'],cwd=repo))
  else: b=subprocess.check_output(['git','cat-file','blob',x['blob']],cwd=repo)
  f=src/target(n,'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b);assert sha(f)==x['source'],n
  if not x['fresh']:assert sha(artifact(n))==x['artifact'],n
 pending={n for n,x in nodes.items() if x['fresh']}
 def compile_node(n):
  deps(n)
  o=lib/target(n,'.olean');o.parent.mkdir(exist_ok=True,parents=True)
  subprocess.run(['lean','-DwarningAsError=true','-o',o,target(n,'.lean')],cwd=src,env=env,check=True)
  assert sha(o)==nodes[n]['artifact'],n
 with ThreadPoolExecutor(3) as pool:
  while pending:
   ready=sorted(n for n in pending if not(set(nodes[n]['direct'])&pending))
   assert ready
   list(pool.map(compile_node,ready));pending.difference_update(ready)
  list(pool.map(deps,[n for n,x in nodes.items() if not x['fresh']]))
 subprocess.run(['leanchecker','LiteralMain'],cwd=src,env=env,check=True)
 for name in ['OriginalTablesCLI','CheckLiteral']:
  if name=='CheckLiteral' and 'MODE_INPUT' not in env:continue
  file=src/(name+'.lean');file.write_bytes((here/'source'/file.name).read_bytes())
  if name=='CheckLiteral':Path(env['MODE_OUTPUT']).mkdir(parents=True,exist_ok=True)
  subprocess.run(['lean','-DwarningAsError=true','-o',lib/(name+'.olean'),file.name],cwd=src,env=env,check=True)
