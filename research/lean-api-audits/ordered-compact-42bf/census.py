import json,gzip,pathlib,hashlib,sys
from pathlib import Path as P
p=P(sys.argv[1]).resolve()/'product/lean';b=json.load(gzip.open(p.parents[1]/'bindings.json.gz'))
def count(x):
 s=x.read_bytes().splitlines()
 return [len(s),sum(bool(q.strip()) for q in s)]
r={};tops=['Patchelf.CLI.Maps','Patchelf.CLI.Flags','Patchelf.Main']
def source(n):
 path=n.replace('.','/')+'.lean'
 return (p/'.lake/packages/Cli' if n.startswith('Cli.') else p)/path
for n in tops:
 mods=[n,*b['setups'][n]['imports']]
 vals=[count(source(m)) for m in mods]; old=list(map(sum,zip(*vals)))
 vals=[count(P('Patchelf/CLI/Maps.lean')) if m=='Patchelf.CLI.Maps' else count(source(m)) for m in mods]
 r[n]={'modules':len(mods),'parent':old,'candidate':list(map(sum,zip(*vals)))}
r['proofFiles']={n:count(P(n)) for n in ['Compact.old','Compact.lean','CompactPair.old','CompactPair.lean','Readback.lean','Cases.lean','Equiv.lean','MipsReferent.lean','Trial.lean','StopCase.lean']}
r['productReverse']={n:hashlib.sha256((P('lib')/(n.replace('.','/')+'.olean')).read_bytes()).hexdigest() for n in [*tops,'Patchelf.CLI.RenameNames']}
print(json.dumps(r,indent=1))
