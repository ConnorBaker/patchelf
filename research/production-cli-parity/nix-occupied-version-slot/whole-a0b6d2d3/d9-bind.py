from pathlib import Path
import json,hashlib
w=Path(__file__).parent.resolve();p=w/'repo/lean';q=w.parent/'native';b=json.loads((q/'bindings.json').read_bytes());assert b['source']=='d9e544f6e1f3d6e0edfe962345efbe9e81490602';H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
S={j['name']:j for s in (p/'.lake/build/ir').rglob('*.setup.json')for j in [json.loads(s.read_bytes())]};seed={'Patchelf.Elf.PrintedRunpath'};affected={n for n,s in S.items()if n in seed or seed.intersection(s['importArts'])}
rows=[];mismatch=[]
for n in S:
 f=n.replace('.','/');sigs={}
 for x in ('.olean','.olean.private','.olean.server','.ir'):
  dest=p/'.lake/build/lib/lean'/(f+x);prior=q/'lib'/(f+x)
  if not dest.exists()and not prior.exists():continue
  assert dest.is_file()and prior.is_file();a,z=H(prior),H(dest);sigs[x]=[a,z]
  if n not in affected and a!=z:mismatch.append([n,x,a,z])
 rows.append([n,'printer-reverse' if n in affected else 'unchanged',sigs])
assert not mismatch,mismatch
(w/'d9-proof-inputs.json').write_text(json.dumps(dict(source=b['source'],affected=sorted(affected),matchedFacetsOutside=sum(len(s) for _,t,s in rows if t=='unchanged'),rows=rows)))
print(len(S),len(affected),sorted(affected))
