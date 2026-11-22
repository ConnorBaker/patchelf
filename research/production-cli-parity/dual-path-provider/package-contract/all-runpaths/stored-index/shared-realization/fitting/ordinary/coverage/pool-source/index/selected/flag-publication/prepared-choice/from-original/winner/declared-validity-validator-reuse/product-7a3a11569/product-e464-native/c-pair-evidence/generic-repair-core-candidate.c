LEAN_EXPORT lean_object* lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_42; lean_object* x_43; lean_object* x_44; lean_object* x_45; lean_object* x_46; lean_object* x_47; lean_object* x_48; lean_object* x_49; lean_object* x_58; lean_object* x_59; lean_object* x_60; lean_object* x_61; lean_object* x_62; lean_object* x_63; lean_object* x_64; lean_object* x_65; uint8_t x_66; uint8_t x_82; lean_object* x_111; uint8_t x_112; 
x_111 = lean_ctor_get(x_5, 1);
x_112 = l_List_isEmpty___redArg(x_111);
if (x_112 == 0)
{
uint8_t x_113; 
x_113 = 1;
x_82 = x_113;
goto block_110;
}
else
{
uint8_t x_114; 
x_114 = 0;
x_82 = x_114;
goto block_110;
}
block_7:
{
lean_object* x_6; 
x_6 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg___closed__1));
return x_6;
}
block_41:
{
lean_object* x_16; uint8_t x_17; 
x_16 = lean_byte_array_size(x_9);
x_17 = lean_nat_dec_le(x_16, x_15);
if (x_17 == 0)
{
lean_dec(x_15);
lean_dec_ref(x_14);
lean_dec(x_13);
lean_dec_ref(x_12);
lean_dec(x_11);
lean_dec_ref(x_10);
lean_dec_ref(x_9);
lean_dec_ref(x_8);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
goto block_7;
}
else
{
lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; uint8_t x_24; 
x_18 = lean_ctor_get(x_12, 3);
lean_inc(x_18);
lean_dec_ref(x_12);
x_19 = lean_nat_add(x_18, x_13);
lean_dec(x_13);
lean_dec(x_18);
x_20 = lean_nat_mod(x_19, x_11);
lean_dec(x_19);
x_21 = lean_nat_sub(x_11, x_20);
lean_dec(x_20);
x_22 = lean_nat_mod(x_21, x_11);
lean_dec(x_21);
x_23 = lean_nat_sub(x_15, x_16);
lean_dec(x_15);
x_24 = lean_nat_dec_le(x_22, x_23);
if (x_24 == 0)
{
lean_dec(x_23);
lean_dec(x_22);
lean_dec_ref(x_14);
lean_dec(x_11);
lean_dec_ref(x_10);
lean_dec_ref(x_9);
lean_dec_ref(x_8);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
goto block_7;
}
else
{
lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; lean_object* x_30; lean_object* x_31; lean_object* x_32; uint8_t x_33; 
x_25 = lean_unsigned_to_nat(0u);
x_26 = lean_nat_sub(x_23, x_22);
lean_dec(x_23);
x_27 = lean_nat_div(x_26, x_11);
lean_dec(x_26);
x_28 = lean_unsigned_to_nat(1u);
x_29 = lean_nat_add(x_27, x_28);
lean_dec(x_27);
x_30 = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(x_30, 0, x_25);
lean_ctor_set(x_30, 1, x_29);
lean_ctor_set(x_30, 2, x_28);
x_31 = ((lean_object*)(lp_patchelf___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Patchelf_Elf_ClassView_PathVersionPlacement_repair_spec__0_spec__0___redArg___closed__0));
x_32 = lp_patchelf___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Patchelf_Elf_ClassView_PathVersionPlacement_repair_spec__0___redArg(x_11, x_22, x_1, x_2, x_10, x_9, x_3, x_8, x_14, x_4, x_30, x_31, x_25);
lean_dec_ref(x_30);
lean_dec_ref(x_8);
lean_dec_ref(x_2);
lean_dec(x_22);
lean_dec(x_11);
x_33 = !lean_is_exclusive(x_32);
if (x_33 == 0)
{
lean_object* x_34; lean_object* x_35; 
x_34 = lean_ctor_get(x_32, 0);
x_35 = lean_ctor_get(x_34, 0);
lean_inc(x_35);
lean_dec(x_34);
if (lean_obj_tag(x_35) == 0)
{
lean_free_object(x_32);
goto block_7;
}
else
{
lean_object* x_36; 
x_36 = lean_ctor_get(x_35, 0);
lean_inc(x_36);
lean_dec_ref(x_35);
lean_ctor_set(x_32, 0, x_36);
return x_32;
}
}
else
{
lean_object* x_37; lean_object* x_38; 
x_37 = lean_ctor_get(x_32, 0);
lean_inc(x_37);
lean_dec(x_32);
x_38 = lean_ctor_get(x_37, 0);
lean_inc(x_38);
lean_dec(x_37);
if (lean_obj_tag(x_38) == 0)
{
goto block_7;
}
else
{
lean_object* x_39; lean_object* x_40; 
x_39 = lean_ctor_get(x_38, 0);
lean_inc(x_39);
lean_dec_ref(x_38);
x_40 = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(x_40, 0, x_39);
return x_40;
}
}
}
}
}
block_57:
{
lean_object* x_50; lean_object* x_51; lean_object* x_52; lean_object* x_53; lean_object* x_54; lean_object* x_55; uint8_t x_56; 
x_50 = lean_ctor_get(x_49, 2);
x_51 = lean_ctor_get(x_48, 1);
lean_inc(x_51);
lean_dec_ref(x_48);
x_52 = lean_ctor_get(x_49, 3);
x_53 = lean_ctor_get(x_50, 1);
x_54 = lean_nat_sub(x_51, x_47);
lean_dec(x_51);
x_55 = lean_nat_sub(x_53, x_52);
x_56 = lean_nat_dec_le(x_54, x_55);
if (x_56 == 0)
{
lean_dec(x_54);
x_8 = x_43;
x_9 = x_42;
x_10 = x_46;
x_11 = x_45;
x_12 = x_44;
x_13 = x_47;
x_14 = x_49;
x_15 = x_55;
goto block_41;
}
else
{
lean_dec(x_55);
x_8 = x_43;
x_9 = x_42;
x_10 = x_46;
x_11 = x_45;
x_12 = x_44;
x_13 = x_47;
x_14 = x_49;
x_15 = x_54;
goto block_41;
}
}
block_81:
{
lean_object* x_67; lean_object* x_68; 
x_67 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg___closed__2));
x_68 = lp_patchelf_Patchelf_Elf_ClassView_need(x_66, x_67);
if (lean_obj_tag(x_68) == 0)
{
uint8_t x_69; 
lean_dec_ref(x_65);
lean_dec_ref(x_64);
lean_dec(x_63);
lean_dec_ref(x_62);
lean_dec(x_61);
lean_dec_ref(x_60);
lean_dec_ref(x_59);
lean_dec_ref(x_58);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_69 = !lean_is_exclusive(x_68);
if (x_69 == 0)
{
return x_68;
}
else
{
lean_object* x_70; lean_object* x_71; 
x_70 = lean_ctor_get(x_68, 0);
lean_inc(x_70);
lean_dec(x_68);
x_71 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_71, 0, x_70);
return x_71;
}
}
else
{
lean_object* x_72; lean_object* x_73; 
lean_dec_ref(x_68);
x_72 = lean_box(0);
lean_inc_ref(x_59);
lean_inc_ref(x_60);
x_73 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_plan(x_1, x_2, x_60, x_59, x_72);
if (lean_obj_tag(x_73) == 0)
{
lean_dec_ref(x_73);
x_42 = x_59;
x_43 = x_58;
x_44 = x_62;
x_45 = x_61;
x_46 = x_60;
x_47 = x_63;
x_48 = x_64;
x_49 = x_65;
goto block_57;
}
else
{
lean_object* x_74; lean_object* x_75; lean_object* x_76; uint8_t x_77; 
x_74 = lean_ctor_get(x_73, 0);
lean_inc(x_74);
lean_dec_ref(x_73);
x_75 = lean_ctor_get(x_74, 0);
lean_inc(x_75);
x_76 = lean_ctor_get(x_74, 1);
lean_inc(x_76);
lean_dec(x_74);
lean_inc_ref(x_1);
x_77 = lp_patchelf_Patchelf_Elf_StoredNeeded_instDecidableLicensed(x_1, x_75, x_76);
if (x_77 == 0)
{
x_42 = x_59;
x_43 = x_58;
x_44 = x_62;
x_45 = x_61;
x_46 = x_60;
x_47 = x_63;
x_48 = x_64;
x_49 = x_65;
goto block_57;
}
else
{
lean_object* x_78; 
lean_inc_ref(x_59);
lean_inc_ref(x_65);
lean_inc_ref(x_3);
x_78 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_writeAt(x_3, x_58, x_65, x_59, x_72);
if (lean_obj_tag(x_78) == 0)
{
lean_dec_ref(x_78);
x_42 = x_59;
x_43 = x_58;
x_44 = x_62;
x_45 = x_61;
x_46 = x_60;
x_47 = x_63;
x_48 = x_64;
x_49 = x_65;
goto block_57;
}
else
{
lean_object* x_79; lean_object* x_80; 
x_79 = lean_ctor_get(x_78, 0);
lean_inc(x_79);
lean_dec_ref(x_78);
lean_inc_ref(x_4);
x_80 = lean_apply_1(x_4, x_79);
if (lean_obj_tag(x_80) == 1)
{
lean_dec_ref(x_65);
lean_dec_ref(x_64);
lean_dec(x_63);
lean_dec_ref(x_62);
lean_dec(x_61);
lean_dec_ref(x_60);
lean_dec_ref(x_59);
lean_dec_ref(x_58);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
return x_80;
}
else
{
lean_dec_ref(x_80);
x_42 = x_59;
x_43 = x_58;
x_44 = x_62;
x_45 = x_61;
x_46 = x_60;
x_47 = x_63;
x_48 = x_64;
x_49 = x_65;
goto block_57;
}
}
}
}
}
}
block_110:
{
lean_object* x_83; 
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_83 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_layout(x_1, x_2, x_82, x_5);
if (lean_obj_tag(x_83) == 0)
{
uint8_t x_84; 
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_84 = !lean_is_exclusive(x_83);
if (x_84 == 0)
{
return x_83;
}
else
{
lean_object* x_85; lean_object* x_86; 
x_85 = lean_ctor_get(x_83, 0);
lean_inc(x_85);
lean_dec(x_83);
x_86 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_86, 0, x_85);
return x_86;
}
}
else
{
lean_object* x_87; lean_object* x_88; 
x_87 = lean_ctor_get(x_83, 0);
lean_inc(x_87);
lean_dec_ref(x_83);
lean_inc_ref(x_3);
x_88 = lp_patchelf_Patchelf_Elf_ClassView_pathNameSource(x_3);
if (lean_obj_tag(x_88) == 0)
{
uint8_t x_89; 
lean_dec(x_87);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_89 = !lean_is_exclusive(x_88);
if (x_89 == 0)
{
return x_88;
}
else
{
lean_object* x_90; lean_object* x_91; 
x_90 = lean_ctor_get(x_88, 0);
lean_inc(x_90);
lean_dec(x_88);
x_91 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_91, 0, x_90);
return x_91;
}
}
else
{
lean_object* x_92; 
x_92 = lean_ctor_get(x_88, 0);
lean_inc(x_92);
lean_dec_ref(x_88);
if (lean_obj_tag(x_92) == 1)
{
lean_object* x_93; lean_object* x_94; lean_object* x_95; 
x_93 = lean_ctor_get(x_92, 0);
lean_inc(x_93);
lean_dec_ref(x_92);
x_94 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg___closed__3));
lean_inc(x_93);
lean_inc_ref(x_3);
x_95 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_layout(x_3, x_93, x_82, x_94);
if (lean_obj_tag(x_95) == 0)
{
uint8_t x_96; 
lean_dec(x_93);
lean_dec(x_87);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_96 = !lean_is_exclusive(x_95);
if (x_96 == 0)
{
return x_95;
}
else
{
lean_object* x_97; lean_object* x_98; 
x_97 = lean_ctor_get(x_95, 0);
lean_inc(x_97);
lean_dec(x_95);
x_98 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_98, 0, x_97);
return x_98;
}
}
else
{
lean_object* x_99; lean_object* x_100; lean_object* x_101; lean_object* x_102; lean_object* x_103; lean_object* x_104; lean_object* x_105; uint8_t x_106; 
x_99 = lean_ctor_get(x_95, 0);
lean_inc(x_99);
lean_dec_ref(x_95);
x_100 = lean_ctor_get(x_87, 1);
lean_inc_ref(x_100);
x_101 = lean_ctor_get(x_87, 2);
lean_inc_ref(x_101);
x_102 = lean_ctor_get(x_87, 3);
lean_inc(x_102);
x_103 = lean_ctor_get(x_87, 5);
lean_inc_ref(x_103);
x_104 = lean_ctor_get(x_87, 6);
lean_inc(x_104);
x_105 = lean_ctor_get(x_99, 5);
lean_inc_ref(x_105);
lean_inc_ref(x_103);
x_106 = l_ByteArray_instBEq_beq(x_103, x_105);
if (x_106 == 0)
{
uint8_t x_107; 
x_107 = 1;
x_58 = x_93;
x_59 = x_103;
x_60 = x_87;
x_61 = x_104;
x_62 = x_100;
x_63 = x_102;
x_64 = x_101;
x_65 = x_99;
x_66 = x_107;
goto block_81;
}
else
{
uint8_t x_108; 
x_108 = 0;
x_58 = x_93;
x_59 = x_103;
x_60 = x_87;
x_61 = x_104;
x_62 = x_100;
x_63 = x_102;
x_64 = x_101;
x_65 = x_99;
x_66 = x_108;
goto block_81;
}
}
}
else
{
lean_object* x_109; 
lean_dec(x_92);
lean_dec(x_87);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_109 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___redArg___closed__5));
return x_109;
}
}
}
}
}
}
