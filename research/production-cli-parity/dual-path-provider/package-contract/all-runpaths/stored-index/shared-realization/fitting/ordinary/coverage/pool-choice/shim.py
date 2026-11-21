import subprocess as sp
from pathlib import Path
defines={}
for line in sp.check_output(['nm','native'],text=True).splitlines():
 t=line.split()
 if len(t)==3: defines[t[-1]]=t[0]
symbols=[l.split()[-1] for l in sp.check_output(['nm','-u','Cheap.o'],text=True).splitlines()]
body=[];asm=[];vars=[]
for i,name in enumerate(symbols):
 if name.startswith('__aarch64_'):continue
 alts=[name,name.replace('l_','lp_patchelf_',1),name.replace('initialize_Patchelf_','initialize_patchelf_Patchelf_')]
 orig=next(n for n in alts if n in defines);addr=defines[orig];var='target_'+str(i);vars.append(var);body.append(f'{var} = p->dlpi_addr + 0x{addr};')
 asm+=[f'.hidden {name}',f'.global {name}',name+':',f'adrp x16, {var}',f'ldr x16,[x16,:lo12:{var}]','br x16']
Path('shims.S').write_text('.text\n'+'\n'.join(asm)+'\n.section .note.GNU-stack,"",%progbits\n')
Path('shims.c').write_text('#define _GNU_SOURCE\n#include <link.h>\n'+'\n'.join('__attribute__((visibility("hidden"))) unsigned long '+v+';' for v in vars)+'\nstatic int cb(struct dl_phdr_info *p,size_t z,void *a){'+'\n'.join(body)+'return 1;}\n__attribute__((constructor)) static void activate(void){dl_iterate_phdr(cb,0);}\n')
