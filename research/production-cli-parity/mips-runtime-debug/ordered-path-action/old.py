from pathlib import Path
import re,subprocess as sp,sys
w,r=map(Path,sys.argv[1:])
defs=[('insertDynamicString','Elf/ClassPlacement'),('replaceSlot','Elf/ClassPathSlot'),('mipsPathMode','Elf/ClassPathSlot'),('setClassPath','Elf/ClassPathSlot'),('mipsModePublication','CLI/Flags'),('flagFile','CLI/Flags')]
for n,name in defs:
 s=sp.check_output(['git','-C',r,'show',f'0586bae6:lean/Patchelf/{name}.lean'],text=True);a=s.index('def '+n+' (');m=re.search(r'^(/--|namespace |def |end Patchelf|theorem )',s[a+1:],re.M);block=s[a:a+1+m.start()].rstrip()
 ns='Patchelf.CLI' if name=='CLI/Flags' else 'Patchelf.Elf.ClassView'
 im='Patchelf.'+name.replace('/','.')
 text=f'import {im}\nnamespace {ns}\nopen Patchelf.Elf\nset_option maxHeartbeats 3500000\nset_option smartUnfolding false\n'
 text+=block.replace('def '+n+' ','def prior_'+n+' ',1)+'\n'
 text+=f'theorem {n}_same : @{n} = @prior_{n} := rfl\n#print axioms {n}_same\nend {ns}\n'
 (w/('Old_'+n+'.lean')).write_text(text)
