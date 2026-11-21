from pathlib import Path
import re,sys,subprocess
w=Path(sys.argv[1]);dst=w/'proof'
items=[('insertDynamicString','Elf/ClassPlacement'),('replaceSlot','Elf/ClassPathSlot'),('mipsPathMode','Elf/ClassPathSlot'),('mipsGrowthVersions','Elf/ClassPathSlot'),('setClassPath','Elf/ClassPathSlot'),('mipsModePublication','CLI/Flags'),('flagFile','CLI/Flags')]
prior=[]
for name,mod in items:
 s=(w/'old/src/Patchelf'/f'{mod}.lean').read_text()
 a=s.index('def '+name+' (');m=re.search(r'^(/--|namespace |def |end Patchelf|theorem )',s[a+1:],re.M);block=s[a:a+1+m.start()].rstrip()
 deps=[n for n in prior if re.search(r'\b'+n+r'\b',block)]
 head='import Patchelf.'+mod.replace('/','.')+'\nimport PriorAction\n'+''.join('import Old_'+n+'\n' for n in deps)
 ns='Patchelf.CLI' if mod=='CLI/Flags' else 'Patchelf.Elf.ClassView'
 head+=f'namespace {ns}\nopen Patchelf.Elf Patchelf.Elf.ClassView\nset_option maxHeartbeats 3500000\nset_option smartUnfolding false\n'
 ds=(['setPathRefs'] if 'setPathRefs' in block else [])+deps
 before=lambda k:'(@setPathRefs ByteArray)' if k=='setPathRefs' else '@'+k
 after=lambda k:'@priorSetPathRefs' if k=='setPathRefs' else '@prior_'+k
 law=lambda k:'specialized' if k=='setPathRefs' else k+'_same'
 if ds:
  params=' '.join('(arg_'+k+' : type_of% '+after(k)+')' for k in ds)
  block=block.replace('def '+name+' ','private def body_'+name+' PARAMS ',1)
  for k in ds: block=re.sub(r'(?:ClassView\.)?\b'+k+r'\b','arg_'+k,block)
  block=block.replace('PARAMS',params)
  old='@body_'+name+' '+' '.join(after(k) for k in ds);new='@body_'+name+' '+' '.join(before(k) for k in ds)
  block+='\ndef prior_'+name+' : type_of% @'+name+' := '+old
  proof='by\n  change @'+name+' = '+old+'\n  calc\n    _ = '+new+' := rfl\n    _ = _ := by rw ['+', '.join(law(k) for k in ds)+']'
 else:
  block=block.replace('def '+name+' ','def prior_'+name+' ',1)
  proof='rfl'
 (dst/f'Old_{name}.lean').write_text(head+block+f'\ntheorem {name}_same : @{name} = @prior_{name} := '+proof+f'\n#print axioms {name}_same\nend {ns}\n')
 prior.append(name)
