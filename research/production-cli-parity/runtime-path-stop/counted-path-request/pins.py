"""Record the observer's actual recursive project imports and source Git bindings."""
import argparse,pathlib,subprocess,json,os,hashlib
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--lean-path',required=True);p.add_argument('--production',type=pathlib.Path,required=True);p.add_argument('--git',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;env={**os.environ,'LEAN_PATH':a.lean_path};todo=[here/'Observe.lean'];seen={};external=set()
def sha(b):return hashlib.sha256(b).hexdigest()
while todo:
 src=todo.pop();name='Observe' if src==here/'Observe.lean' else '.'.join(src.relative_to(a.production).with_suffix('').parts)
 if name in seen:continue
 r=subprocess.run([a.lean,'--deps',src],cwd=here,env=env,capture_output=True,text=True);assert r.returncode==0,(r.stdout,r.stderr)
 deps=[]
 for line in r.stdout.splitlines():
  f=pathlib.Path(line);marker='/Patchelf/'
  if marker not in str(f):external.add(str(f));continue
  rel=pathlib.Path('Patchelf')/str(f).split(marker,1)[1];target=a.production/rel.with_suffix('.lean')
  deps.append(str(f));todo.append(target)
 raw=src.read_bytes();record=dict(source=str(src),sha256=sha(raw),directProjectArtifacts=[dict(path=x,sha256=sha(pathlib.Path(x).read_bytes())) for x in deps],physical=len(raw.splitlines()),nonblank=sum(bool(x.strip()) for x in raw.splitlines()))
 if src!=here/'Observe.lean':
  rel='lean/'+str(src.relative_to(a.production));original=subprocess.check_output(['git','-C',a.git,'show','ba409658:'+rel]);assert original==raw,(name,'source differs from ba409658');record['gitBlobExact']=True
 seen[name]=record
out=dict(parent='ba409658e258ab1f15f7b4905f749b9c9407d891',project=seen,externalArtifacts=[dict(path=x,sha256=sha(pathlib.Path(x).read_bytes())) for x in sorted(external)],scope='Actual --deps source+artifact census with exact Git source bindings, not a fresh whole parent build or proof of all imported artifact transitive source ancestry.')
a.out.write_text(json.dumps(out,indent=2)+'\n');print('PASS',len(seen),'project source bindings; all production sources Git-exact')
