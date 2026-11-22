LEAN_EXPORT lean_object* lp_patchelf_Patchelf_CLI_PathOccurrences_validatedRepair(lean_object* x_1, lean_object* x_2, lean_object* x_3, uint8_t x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_6 = lean_box(x_4);
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_7 = lean_alloc_closure((void*)(lp_patchelf_Patchelf_CLI_PathOccurrences_validatedRepair___lam__0___boxed), 5, 4);
lean_closure_set(x_7, 0, x_1);
lean_closure_set(x_7, 1, x_2);
lean_closure_set(x_7, 2, x_3);
lean_closure_set(x_7, 3, x_6);
x_8 = ((lean_object*)(lp_patchelf_Patchelf_CLI_PathOccurrences_validatedRepair___closed__0));
x_9 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg(x_1, x_2, x_5, x_7, x_8);
return x_9;
}
}
