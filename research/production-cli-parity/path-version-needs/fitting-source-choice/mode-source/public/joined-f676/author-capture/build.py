from pathlib import Path
import argparse,json,gzip,hashlib,re,shutil,os,subprocess,concurrent.futures
D=Path(__file__).parent;p=argparse.ArgumentParser();p.add_argument('--product',type=Path,required=True);args=p.parse_args();P=args.product.resolve();S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64');B=Path('/tmp/patchelf-shape-public-TJmdNjrx');A=json.loads(gzip.decompress((D/'parent.json.gz').read_bytes()));H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();affected=set()
for n,r in A.items():
 rel=Path(*n.split('.')).with_suffix('.lean');root={'research':D/'source','Cli':P/'.lake/packages/Cli'}.get(r['category'],P);f=root/rel
 if H(f)!=r['sourceSha']:affected.add(n)
while True:
 old=len(affected);affected.update(n for n,r in A.items() if affected&set(r['direct']))
 if old==len(affected):break
research={n for n,r in A.items() if r['category']=='research'};todo=research&affected
(D/'source-reverse.json').write_text(json.dumps({'all':sorted(affected),'research':sorted(todo),'inherited':sorted(research-todo)},indent=2));print('research fresh',len(todo),'retained',len(research-todo),flush=True)
for n,r in A.items():
 rel=Path(*n.split('.'))
 if r['category']=='research':
  if n in todo:continue
  root=B/'lib'
 else:root=(P if r['category']=='product' else P/'.lake/packages/Cli')/'.lake/build/lib/lean'
 for ext,sha in r['facets'].items():
  src=Path(str(root/rel)+ext);dst=Path(str(D/'lib'/rel)+ext)
  if r['category']=='research':assert H(src)==sha,(n,ext)
  dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.exists():dst.symlink_to(src.resolve())
for n in todo:
 for ext in ['.olean','.olean.private','.olean.server','.ir']:
  p=Path(str(D/'lib'/Path(*n.split('.')))+ext)
  if p.is_symlink():p.unlink()
imports={n:set(re.findall(r'^(?:(?:public|meta) )*import ([\w.]+)',(D/'source'/Path(*n.split('.'))).with_suffix('.lean').read_text(),re.M)) for n in research}
env=os.environ.copy();env['LEAN_PATH']=str(D/'lib');env['PATH']=str(S/'bin')+':'+env['PATH'];done=set(A)-todo;blocked=set()
def run(n):
 f=(D/'source'/Path(*n.split('.'))).with_suffix('.lean');out=(D/'lib'/Path(*n.split('.'))).with_suffix('.olean')
 if out.exists() and out.stat().st_mtime>=f.stat().st_mtime:return True
 r=subprocess.run([S/'bin/lean','-j1','-DwarningAsError=true','--root='+str(D/'source'),'-o',out,f],cwd=D/'source',env=env,text=True,capture_output=True);(D/'log'/n).write_text(r.stdout+r.stderr);print(n,r.returncode,flush=True);return r.returncode==0
while todo-done-blocked:
 group=sorted(n for n in todo-done-blocked if (imports[n]&set(A))<=done)
 if not group:break
 with concurrent.futures.ThreadPoolExecutor(3) as ex:
  for n,ok in zip(group,ex.map(run,group)):(done if ok else blocked).add(n)
(D/'state.json').write_text(json.dumps({'done':sorted(done&research),'blocked':sorted(blocked),'remaining':sorted(todo-done)},indent=2));print('blocked',blocked,'remaining',todo-done,flush=True)
