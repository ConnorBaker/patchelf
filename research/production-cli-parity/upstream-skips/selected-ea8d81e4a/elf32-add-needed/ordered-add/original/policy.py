from pathlib import Path
import sys
t=Path(sys.argv[1]);source=Path(sys.argv[2]);s=(source/'Patchelf/Elf/OrderedAdd.lean').read_text()
flags=(source/'Patchelf/CLI/Flags.lean').read_text()
for mode in ['compact','sparse']:
 x=s.replace('(page : Nat) (compact : Bool)','(page : Nat)')
 i=x.index('  let aligned :=');j=x.index('  need (used ≤',i)
 prefix=x[i:x.index('  let align :=',i)] if mode=='compact' else x[x.index('  let align :=',i):x.index('  let dynFile :=',i)]
 v='  let dynFile := aligned\n  let next := newFileVA\n' if mode=='compact' else '  let dynFile := delta+dyn.file.pos-stride\n  let next := old-stride\n'
 x=x[:i]+prefix+v+x[j:];a=x.index(' && (compact || delta');b=x.index(' &&\n    idx.all',a)
 x=x[:a]+('' if mode=='compact' else ' && delta ≤ 16*1024*1024 && idx.all (fun i => prog i .kind != 1 || i == ri ||\n    !(ClassView.Span.mk next stride).overlaps ⟨prog i .address,prog i .memorySize⟩)')+x[b:]
 a=x.index('  let carrier :=');b=x.index('  let mut out',a)
 x=x[:a]+('  let carrier := src ++ ⟨Array.replicate (compactStop-src.size) 0⟩\n' if mode=='compact' else '  let carrier := src ++ ⟨Array.replicate (delta-src.size) 0⟩ ++ src.extract 0 (rw .offset+rw .fileSize)\n')+x[b:]
 a=x.index('  if compact then');b=x.index('  else\n',a);c=x.index('  out ← put out f.program (v.phBase pi)',b)
 chosen=x[a+len('  if compact then\n'):b] if mode=='compact' else x[b+7:c]
 x=x[:a]+''.join(l[2:] for l in chosen.splitlines(True))+x[c:]
 a=x.index('    if !compact');b=x.index('    if s.kind == 2',a)
 x=x[:a]+('' if mode=='compact' else x[a:b].replace('!compact && ',''))+x[b:]
 assert 'compact : Bool' not in x
 d=t/('price-'+mode);d.mkdir(exist_ok=True)
 if mode=='compact':x=x.replace('def prepareLayout (src name : ByteArray) (page : Nat)', 'def prepareLayout (src name : ByteArray) (_page : Nat)')
 (d/'OrderedAdd.lean').write_text(x)
 y=flags.replace('def checkedAddLayout (src name : ByteArray) (page : Nat) (compact : Bool)', 'def addBeforeDynamic (src name : ByteArray) (page : Nat)').replace('prepareLayout src name page compact','prepareLayout src name page')
 a=y.index('def addBeforeDynamic',y.index('def addBeforeDynamic')+1);b=y.index('/-- After ordinary ADD',a);y=y[:a]+y[b:]
 (d/'Flags.lean').write_text(y)
 print(mode,len(x.splitlines()),len(y.splitlines()),'delta from joined two-policy source',len(x.splitlines())+len(y.splitlines())-len(s.splitlines())-len(flags.splitlines()))
