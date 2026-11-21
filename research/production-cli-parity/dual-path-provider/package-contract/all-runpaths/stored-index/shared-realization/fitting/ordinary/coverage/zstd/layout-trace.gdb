set pagination off
set confirm off
set debuginfod enabled off
set disable-randomization off
break *lp_patchelf_Patchelf_Elf_growEOFWith
commands
silent
printf "growEOFWith: loadGrowth object=%lu (Lean Option.none=1)\n", $x2
continue
end
break *lp_patchelf_Patchelf_Elf_extendLoadAt
commands
silent
printf "extendLoadAt reached\n"
continue
end
run
