"""Compare actual earlier and later source and operation observations, including errors."""
import argparse,gzip,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('observations','pure','objects','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();root=Path(__file__).parent
read=lambda f:json.loads(gzip.decompress(f.read_bytes()))
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=read(root/'5df-command-52.json.gz')['cases']
base=read(root/'5df-pure-52.json.gz')
latest=json.loads(a.observations.read_text())
want={k:{phase:(row['source'] if phase=='source' else row[phase]['emitted'])['reads']
         for phase in ('source','set','remove') if phase=='source' or 'emitted' in row[phase]}
      for k,row in raw.items()}
assert want==latest
assert json.loads(a.pure.read_text())==base
objects={}
for name in ('StoredRunpathReader','StoredRunpathStop','ClassPathSlot'):
    f=a.objects/'Patchelf/Elf'/(name+'.olean');objects[name]=sha(f.read_bytes())
result={'ordinaryTree':'9796eb3d','objects':objects,'cases':len(base),
        'observations':sum(map(len,want.values())),'entireReaderJSON':sha(a.observations.read_bytes()),
        'entirePureJSON':sha(a.pure.read_bytes()),
        'pureSuccesses':{phase:sum(r[phase]['operation']=='ok' for r in base.values()) for phase in ('set','remove')}}
a.out.write_text(json.dumps(result,indent=2)+'\n')
