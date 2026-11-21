set pagination off
set confirm off
set debuginfod enabled off
set $reads = 0
set $checked = 0
break lp_patchelf_Patchelf_Elf_ClassView_pathNameSource
commands
silent
set $reads = $reads + 1
continue
end
break lp_patchelf_Patchelf_Elf_ClassView_MappedPathSet_checkRaw
commands
silent
set $checked = $checked + 1
continue
end
run
printf "reads=%d checkRaw=%d status=%d\n", $reads,$checked,$_exitcode
