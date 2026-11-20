"""Read the same frozen before/actual ordinary after bytes using the chosen production objects."""
import argparse,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('lean','cases','decoys','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
rows=json.loads((a.cases/'result.json').read_text())['cases']
files=[a.cases/k/s for k,row in rows.items() for s in ('source','set','remove') if s=='source' or 'emitted' in row[s]]
r=subprocess.run([a.lean,'--run',Path(__file__).with_name('Probe.lean'),a.decoys/'decoy-1541/output',*files],capture_output=True,text=True,check=True)
data={}
for line in r.stdout.splitlines():
    file,*cols=line.split('\t')
    f=Path(file);data.setdefault(f.parent.name,{})[f.name]=cols
a.out.write_text(json.dumps(data,indent=2)+'\n')
