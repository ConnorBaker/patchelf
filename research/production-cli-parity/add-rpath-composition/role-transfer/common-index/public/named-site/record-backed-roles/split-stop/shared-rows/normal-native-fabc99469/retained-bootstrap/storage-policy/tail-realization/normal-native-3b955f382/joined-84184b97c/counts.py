from paired import *
import re
inputs=['3b955f38218be1f21382f13dcda07fad4fbd3e68','56515785aaafeceb189e18b0adf97e3495c27195',(d/'rev').read_text().strip()]
res={}
for pin in inputs:
 files=sp.check_output(['git','-C',r,'ls-tree','-r','--name-only',pin,'lean'],text=True).splitlines()
 ls={f:sp.check_output(['git','-C',r,'show',pin+':'+f]).decode() for f in files if f.endswith('.lean')}
 src={f.removeprefix('lean/').removesuffix('.lean').replace('/','.'):s for f,s in ls.items() if f=='lean/Patchelf.lean' or f.startswith('lean/Patchelf/')}
 for f in (d/'product/lean/.lake/packages/Cli/Cli').rglob('*.lean'):src['Cli.'+str(f.relative_to(d/'product/lean/.lake/packages/Cli/Cli').with_suffix('')).replace('/','.')]=f.read_text()
 def deps(n):
  hit=set()
  def go(k):
   if k in hit:return
   hit.add(k)
   for m in re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',src[k],re.M):
    if m in src:go(m)
  go(n);return hit
 def costs(sel):
  return [len(sel),sum(len(v.splitlines()) for v in sel),sum(sum(bool(a.strip()) for a in v.splitlines())for v in sel)]
 main,lib=deps('Patchelf.Main'),deps('Patchelf')
 res[pin]={'maintained-product':costs([v for k,v in src.items() if k.startswith('Patchelf')]),'tracked-lean-including-tests':costs(ls.values()),'Main':costs([src[k]for k in main]),'library':costs([src[k] for k in lib]),'Main-and-library':costs([src[k] for k in main|lib]),'libraryLeaves':sorted(lib),'MainLeaves':sorted(main)}
print([(k,{n:v for n,v in row.items() if n not in ('libraryLeaves','MainLeaves')})for k,row in res.items()])
actual=load(d/'main.json.gz')['modules'];assert set(actual)==main,(main^set(actual))
put('costs.json.gz',res)
