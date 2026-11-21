from pathlib import Path as P
import argparse,gzip,json,hashlib,os,subprocess as sp
ap=argparse.ArgumentParser()
for k in ('repo','sdk','lib','destination'):ap.add_argument(k,type=P)
ap.add_argument('--cases',nargs='*',type=P,default=[])
a=ap.parse_args();r,sdk,lib,d=map(P.resolve,(a.repo,a.sdk,a.lib,a.destination))
d.mkdir(exist_ok=False,parents=True);here=P(__file__).resolve().parent
g=lambda *x:sp.check_output(['git','-C',r,*x]);reg=json.loads(gzip.decompress((here/'graph.json.gz').read_bytes()));sup=json.loads((here/'support.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ,LEAN_PATH=str(d)+':'+str(lib),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
def run(*x):sp.run(x,cwd=d,env=env,check=True)
order='NoteMemoryView ProjectedSpellingPool ReadWindow Fields HeaderProjection TableProjection MipsRowScan DefaultFit CapacityInclusion ProjectedHeaders Rows Source PublicDebug Joined Literal Exit Referent RunProof'.split()
for n in order:
 rec=reg[n];src=g('show',sup['revision']+':'+sup['source'][n]) if n in sup['source'] else (here/(n+'.lean')).read_bytes();assert H(src)==rec['source'],n
 (d/(n+'.lean')).write_bytes(src)
 for k,h in rec['imports'].items():
  f=(d if k in order else lib)/P(*k.split('.')).with_suffix('.olean');assert H(f.read_bytes())==h,k
 run('lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
 assert H((d/(n+'.olean')).read_bytes())==rec['olean'],n
for n in ['Exit','Literal','Joined','Referent','CapacityInclusion','DefaultFit']:run('leanchecker',n)
if a.cases:run('lean','--run','RunProof.lean',*(p.resolve() for p in a.cases))
