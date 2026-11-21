import gzip,json,subprocess as sp,sys
from pathlib import Path
w=Path(sys.argv[1]);repo=Path(sys.argv[2]);g=lambda *a:sp.check_output(['git','-C',repo,*a])
reg=json.loads(gzip.decompress(g('show','980447af:research/production-cli-parity/interpreter-path/grouped-mips/final/bindings.json.gz')))['records'];bins=json.loads(gzip.decompress((w/'product-bindings.json.gz').read_bytes()))
def count(b):return [b.count(b'\n'),sum(bool(q.strip()) for q in b.splitlines()),len(b)]
roots={'public':'Patchelf.Main','class':'Patchelf.Elf.ClassPathSlot'}
d={}
def cone(n):
 if n not in d:d[n]={n}.union(*(cone(i) for i in reg[n]['direct']))
 return d[n]
out={}
for k,node in roots.items():
 names=cone(node); diff={};result={}
 for tag in bins:
  vals=[];cliBytes=False
  for n in names:
   r=reg[n];p='lean/'+n.replace('.','/')+'.lean'
   if n.startswith('Cli.'): vals.append([r['physical'],r['nonblank'],0]);cliBytes=True;continue
   old=g('show','1f7b21e59:'+p);path=w/'candidate/src'/p.removeprefix('lean/');new=path.read_bytes() if path.exists() else old
   if new!=old:diff[n]=[a-b for a,b in zip(count(new),count(old))]
   vals.append(count(old if tag=='original' else new))
  result[tag]=dict(modules=len(names),directImports=sum(len(reg[n]['direct']) for n in names),transitiveBindings=sum(len(cone(n))-1 for n in names),physical=sum(x[0] for x in vals),nonblank=sum(x[1] for x in vals))
 out[k]=dict(**result,changed=diff,sourceBytesDelta=sum(d[2] for d in diff.values()))
assert out['public']['candidate']['physical']-out['public']['original']['physical']==-3
(w/'cost.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
