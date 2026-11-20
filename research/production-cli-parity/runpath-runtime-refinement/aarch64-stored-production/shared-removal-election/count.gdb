set pagination off
set confirm off
set $nread=0
break lp_patchelf_Patchelf_Elf_ClassView_StoredRunpath_read
commands
silent
set $nread=$nread+1
continue
end
run
printf "reader=%d\n", $nread
