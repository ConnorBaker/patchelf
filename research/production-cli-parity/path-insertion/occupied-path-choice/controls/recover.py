"""Exercise first usable source representative after electing fewer PHT lanes."""
from pathlib import Path
import argparse,subprocess,os,hashlib,struct,json
p=argparse.ArgumentParser()
for k in ('records','api','lean','prod','imports','out','expected'):p.add_argument('--'+k,required=True)
a=p.parse_args();q=Path(a.out);q.mkdir();r=Path(a.prod);api=Path(a.api);src=q/'source';request=q/'rawFF';request.write_bytes(b'\xff')
b=bytearray(Path(a.records).read_bytes());struct.pack_into('<QQ',b,320,464,464);src.write_bytes(b)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
env=os.environ|{'LEAN_PATH':os.pathsep.join([str(api),a.imports,str(r/'.lake/build/lib/lean'),str(r/'.lake/packages/Cli/.lake/build/lib/lean')])}
report={'source':sha(src),'selected':{p.name:sha(p) for p in api.iterdir() if p.is_file()},'cases':{}}
for w in ('none','1'):
 t=q/w;t.write_bytes(b'sentinel')
 run=subprocess.run([a.lean,'--run',api/'OccupiedMain.lean',src,request,t,*([w] if w!='none' else [])],env=env,capture_output=True)
 ret=({'before':{'none':1,'1':0},'after':{'none':0,'1':0}}[a.expected][w]);assert run.returncode==ret,(w,run.returncode,run.stderr)
 if ret:assert t.read_bytes()==b'sentinel' and b'source relocation sample changed under normalization' in run.stderr
 else:assert sha(t)=='1cfbbfec29775fb7a052938e1b7028696fa1d908173476467fc9633152fa47b1'
 report['cases'][w]={'exit':run.returncode,'diagnostic':run.stderr.decode().strip(),'output_or_sentinel':sha(t)}
(q/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
