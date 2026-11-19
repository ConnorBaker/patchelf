import argparse,os,pathlib,subprocess,json,tempfile,hashlib
p=argparse.ArgumentParser()
for k in ['lake','mathlib','imports','left','right','out']:p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);w=pathlib.Path(tempfile.mkdtemp(prefix='raw-gnu-',dir=a.out.resolve()))
src=pathlib.Path(__file__).resolve().parent/'sources/RawGNUControl.lean'
env=dict(os.environ,LEAN_PATH=str(a.imports.resolve()))
for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']:env.pop(k,None)
cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(src),str(a.left.resolve()),str(a.right.resolve())]
pins={str(q.resolve()):hashlib.sha256(q.read_bytes()).hexdigest() for q in [a.left,a.right]}
r=subprocess.run(cmd,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True)
record={'command':cmd,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'input_hashes':pins,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
(w/'report.json').write_text(json.dumps(record,indent=2)+'\n');print(w/'report.json')
assert all(hashlib.sha256(pathlib.Path(q).read_bytes()).hexdigest()==h for q,h in pins.items())
assert r.returncode==0 and 'warning:' not in r.stdout+r.stderr
