"""Compare actual pure, StateT and independently executed normal paths."""
import argparse, concurrent.futures,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('product','binary','sdk','world','ordinary','out'):
 p.add_argument('--'+key,required=True,type=lambda s:Path(s).resolve())
a=p.parse_args();here=Path(__file__).resolve().parent
a.out.mkdir(parents=True,exist_ok=False)
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
env=os.environ|{'LEAN_PATH':os.pathsep.join(str(f) for f in [a.product/'.lake/build/lib/lean',a.product/'.lake/packages/Cli/.lake/build/lib/lean'])}
suffixes='program-partial section-partial dyn-link sym-link both-links sym-addr dyn-addr pool-restored-sym-link pool-restored-dyn-link pool-restored-sym-addr'.split()
def run_case(s):
 label='1540-output-'+s; src=a.world/label/'source';expected=a.ordinary/('normalB-'+label+'-remove')
 out=a.out/label;out.mkdir();dest=out/'removed';srcSHA=h(src)
 cmd=[str(a.binary),'--remove-rpath','--output',str(dest),str(src)]
 native=subprocess.run(cmd,capture_output=True,timeout=45);assert native.returncode==0,(s,native.stderr)
 assert h(expected)==h(dest) and h(src)==srcSHA,(s,expected)
 cmd=[str(a.sdk/'bin/lean'),'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','--run','TypedBranches.lean',str(src),str(dest),str(out/'unused')]
 r=subprocess.run(cmd,capture_output=True,cwd=here,env=env,timeout=90)
 (out/'out.txt').write_bytes(r.stdout+r.stderr)
 assert r.returncode==0,(s,r.stdout,r.stderr)
 d=dict(kv.split('=',1) for line in r.stdout.decode().splitlines() for kv in line.split(';'))
 assert d['pureIsNormal']=='true' and h(src)==srcSHA
 return (s,dict(original=srcSHA,removed=h(dest),old_case_output=h(expected),response=d,stderr=native.stderr.decode(),stdout=native.stdout.decode()))
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 result=dict(pool.map(run_case,suffixes))
(a.out/'report.json').write_text(json.dumps({'version':'a2ff','binary':h(a.binary),'probe_source':h(here/'TypedBranches.lean'),'probe_object':h(here/'TypedBranches.olean') if (here/'TypedBranches.olean').is_file() else None,'cases':result},sort_keys=True,indent=2)+'\n')
