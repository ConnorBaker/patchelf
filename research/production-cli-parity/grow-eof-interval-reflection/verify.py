import pathlib,json,hashlib,re,argparse
p=argparse.ArgumentParser()
p.add_argument('--parent-lean',type=pathlib.Path,required=True)
p.add_argument('--successor-lean',type=pathlib.Path,required=True)
p.add_argument('--evidence',type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent)
p.add_argument('--out',type=pathlib.Path,required=True)
config=p.parse_args()
D=config.evidence;P=config.parent_lean.resolve();W=config.successor_lean.resolve()
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
import gzip
parent=json.loads(gzip.decompress((D/'parent-check.json.gz').read_bytes()));reverse=set(parent['reverse']);records={};bad=[];checks=0
for setup in (W/'.lake/build/ir').rglob('*.setup.json'):
 r=json.loads(setup.read_text());n=r['name']
 if not n.startswith('Patchelf'):continue
 if n in reverse and n!='Patchelf.Elf.GrowEOF':
  assert str(W) in r['importArts']['Patchelf.Elf.GrowEOF'][0],(n,'not fresh')
 for k,vs in r['importArts'].items():
  if not k.startswith(('Patchelf','Cli')):continue
  for v in vs:
   a=pathlib.Path(v);rel=pathlib.Path(str(pathlib.Path(*k.split('.')))+a.name[len(k.split('.')[-1]):])
   b=W/('.lake/packages/Cli/.lake/build/lib/lean' if k.startswith('Cli') else '.lake/build/lib/lean')/rel
   if not a.exists() or not b.exists() or H(a)!=H(b):bad.append([n,k,v,str(b)])
   checks+=1
  if k.startswith('Patchelf'):
   original=pathlib.Path(vs[0].split('/.lake/build/lib/lean/')[0])/pathlib.Path(*k.split('.')).with_suffix('.lean')
   current=W/pathlib.Path(*k.split('.')).with_suffix('.lean')
   if not original.exists() or H(original)!=H(current):bad.append(['source',n,k,str(original)])
 records[n]={'setup_sha256':H(setup),'source_sha256':H(W/pathlib.Path(*n.split('.')).with_suffix('.lean')),'imports':r['importArts']}
assert not bad,bad[:3]
def cost(base,name):
 s=base/'.lake/build/ir'/pathlib.Path(*name.split('.')).with_suffix('.setup.json');r=json.loads(s.read_text())
 ns=sorted({name}|{n for n in r['importArts'] if n.startswith(('Patchelf','Cli'))})
 files=[base/pathlib.Path(*n.split('.')).with_suffix('.lean') if n.startswith('Patchelf') else base/'.lake/packages/Cli'/pathlib.Path(*n.split('.')).with_suffix('.lean') for n in ns]
 assert all(f.exists() for f in files)
 return {'modules':len(ns),'physical':sum(len(f.read_text().splitlines()) for f in files),'nonblank':sum(sum(bool(x.strip()) for x in f.read_text().splitlines()) for f in files),'module_names':ns}
counts={}
for label in ['before','after']:
 log=(D/('audit-'+label+'.log')).read_text();assert 'error:' not in log and 'warning:' not in log
 ax={a.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]',log) for a in group.split(',')}
 assert ax<={'propext','Classical.choice','Quot.sound'}
 counts[label]={'owned':log.count('OWNED '),'axioms':sorted(ax)}
result={'parent':'dd99d710ae813d62373c5b63e9d93a4ebf01c737','fresh_reverse':len(reverse),'actual_facet_bindings':checks,'mismatches':0,'audits':counts,'costs':{n:{'before':cost(P,n),'after':cost(W,n)} for n in ['Patchelf.Elf.GrowEOF','Patchelf.Main','Patchelf']},'records':records}
config.out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['records','costs']}));print(json.dumps({n:{l:{k:v for k,v in c.items() if k!='module_names'} for l,c in pair.items()} for n,pair in result['costs'].items()}))
