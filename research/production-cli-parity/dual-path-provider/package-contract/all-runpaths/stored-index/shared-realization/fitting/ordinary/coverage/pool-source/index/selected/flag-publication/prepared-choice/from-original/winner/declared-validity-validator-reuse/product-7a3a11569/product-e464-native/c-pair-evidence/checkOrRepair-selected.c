LEAN_EXPORT lean_object* lp_patchelf_Patchelf_CLI_PathOccurrences_checkOrRepair(lean_object* x_1, lean_object* x_2, lean_object* x_3, uint8_t x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
lean_inc_ref(x_5);
lean_inc_ref(x_3);
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_6 = lp_patchelf_Patchelf_CLI_PathOccurrences_check(x_1, x_2, x_3, x_4, x_5);
if (lean_obj_tag(x_6) == 0)
{
lean_object* x_7; 
x_7 = lp_patchelf_Patchelf_CLI_PathOccurrences_repairVersion(x_1, x_2, x_3, x_4, x_5);
if (lean_obj_tag(x_7) == 0)
{
lean_dec_ref(x_7);
return x_6;
}
else
{
lean_dec_ref(x_6);
return x_7;
}
}
else
{
lean_dec_ref(x_5);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
return x_6;
}
}
}
