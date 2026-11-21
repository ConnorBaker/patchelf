set pagination off
set confirm off
set debuginfod enabled off
break *lp_patchelf_Patchelf_Elf_ClassView_MappedPathSet_shortened
run
python
import time
print('input PC',gdb.execute('x/i $pc',to_string=True).strip())
stop=int(gdb.parse_and_eval('$lr'))
gdb.execute('tbreak *'+hex(stop))
gdb.execute('set $pc = lp_patchelf_Patchelf_Elf_ClassView_MappedPathSet_moveRawPool')
start=time.monotonic()
gdb.execute('continue')
print('native move seconds',time.monotonic()-start,'result constructor tag', int(gdb.parse_and_eval('*(unsigned char *)($x0+7)')))
end
continue
