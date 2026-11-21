"""Check unchanged theorem types quoted from the baseline, including all named binders."""
import pathlib,re,subprocess,sys
repo,rev,d= sys.argv[1:];d=pathlib.Path(d)
sources=['OpToElfFactor','OpAdapterPreservation','OpToElfFactorGrow','OpToElfFactorGrowDynstr','GrowEOFDisjointOfBase']
out=['import Patchelf','open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.Adapter','namespace Patchelf.Elf','set_option linter.unusedVariables false']
counts={}
named=[]
for mod in sources:
 s=subprocess.check_output(['git','-C',repo,'show',rev+':lean/Patchelf/Elf/'+mod+'.lean']).decode()
 s=re.sub(r'/\-.*?\-/',' ',s,flags=re.S);s=re.sub(r'--[^\n]*','',s)
 for m in re.finditer(r'(?m)^(?:@\[simp\] )?theorem ([\w.]+)\s*',s):
  name=m[1]
  if mod != 'OpToElfFactor' and not (name.startswith('tierD_roundtrip_of_') or name.endswith('_tierD_roundtrip_derived')):continue
  z=s[m.end():];level=0;sep=None;end=None
  for i,ch in enumerate(z):
   if level==0:
    if z[i:i+2]==':=':end=i;break
    if ch==':' and sep is None:sep=i
   if ch in '({[⦃':level+=1
   if ch in ')}]⦄':level-=1
  assert sep is not None and end>sep,(name,sep,end)
  binders=z[:sep].strip();body=z[sep+1:end].strip()
  out.append('theorem historical_'+name.replace('.', '_')+' : ∀ '+binders+',\n  '+body+' := @'+name+'\n')
  if 'tierD_roundtrip' in name:
   keys=[];depth=0
   for i,ch in enumerate(binders):
    if ch in '({[⦃':
     if depth==0:
      match=re.match(r"[(\{]\s*([\w' ]*?)\s*:",binders[i:])
      assert match,(name,binders[i:i+50])
      keys.extend(match[1].split())
     depth+=1
    if ch in ')}]⦄':depth-=1
   named.append('theorem names_'+name+' '+binders+' : '+body+' :=\n  @'+name+' '+' '.join('('+k+' := '+k+')' for k in keys)+'\n')
  counts[mod]=counts.get(mod,0)+1
out.extend(named);out.append('end Patchelf.Elf');(d/'OldAPI.lean').write_text('\n'.join(out)+'\n');print(counts)
