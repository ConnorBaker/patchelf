LEAN_EXPORT lean_object* lp_patchelf_Patchelf_CLI_PathOccurrences_repairVersion___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, uint8_t x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; uint8_t x_7; 
x_6 = lp_patchelf_Patchelf_CLI_PathOccurrences_check(x_1, x_2, x_3, x_4, x_5);
if (lean_obj_tag(x_6) == 0)
{
return x_6;
}
else
{
lean_object* x_14; lean_object* x_15; 
x_14 = lean_ctor_get(x_6, 0);
lean_inc(x_14);
x_15 = lp_patchelf_Patchelf_Elf_validateBytes(x_14);
if (lean_obj_tag(x_15) == 0)
{
uint8_t x_16; 
lean_dec_ref(x_15);
x_16 = 0;
x_7 = x_16;
goto block_13;
}
else
{
uint8_t x_17; 
lean_dec_ref(x_15);
x_17 = 1;
x_7 = x_17;
goto block_13;
}
}
block_13:
{
lean_object* x_8; lean_object* x_9; 
x_8 = ((lean_object*)(lp_patchelf_Patchelf_CLI_PathOccurrences_repairVersion___lam__0___closed__0));
x_9 = lp_patchelf_Patchelf_Elf_ClassView_need(x_7, x_8);
if (lean_obj_tag(x_9) == 0)
{
uint8_t x_10; 
lean_dec_ref(x_6);
x_10 = !lean_is_exclusive(x_9);
if (x_10 == 0)
{
return x_9;
}
else
{
lean_object* x_11; lean_object* x_12; 
x_11 = lean_ctor_get(x_9, 0);
lean_inc(x_11);
lean_dec(x_9);
x_12 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_12, 0, x_11);
return x_12;
}
}
else
{
lean_dec_ref(x_9);
return x_6;
}
}
}
}
