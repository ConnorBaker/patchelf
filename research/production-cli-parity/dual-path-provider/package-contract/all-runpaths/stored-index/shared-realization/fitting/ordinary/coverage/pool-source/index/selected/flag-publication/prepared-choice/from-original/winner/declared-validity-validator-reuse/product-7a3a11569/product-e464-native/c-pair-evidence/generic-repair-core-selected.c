LEAN_EXPORT lean_object* lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_42; lean_object* x_43; lean_object* x_44; lean_object* x_45; lean_object* x_46; lean_object* x_47; lean_object* x_48; lean_object* x_49; lean_object* x_58; lean_object* x_59; lean_object* x_60; lean_object* x_61; lean_object* x_62; lean_object* x_63; lean_object* x_64; lean_object* x_65; lean_object* x_66; lean_object* x_68; lean_object* x_69; lean_object* x_70; lean_object* x_71; lean_object* x_72; lean_object* x_73; lean_object* x_74; lean_object* x_75; uint8_t x_76; uint8_t x_92; lean_object* x_121; uint8_t x_122; 
x_121 = lean_ctor_get(x_5, 1);
x_122 = l_List_isEmpty___redArg(x_121);
if (x_122 == 0)
{
uint8_t x_123; 
x_123 = 1;
x_92 = x_123;
goto block_120;
}
else
{
uint8_t x_124; 
x_124 = 0;
x_92 = x_124;
goto block_120;
}
block_7:
{
lean_object* x_6; 
x_6 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___closed__1));
return x_6;
}
block_41:
{
lean_object* x_16; uint8_t x_17; 
x_16 = lean_byte_array_size(x_8);
x_17 = lean_nat_dec_le(x_16, x_15);
if (x_17 == 0)
{
lean_dec(x_15);
lean_dec_ref(x_14);
lean_dec_ref(x_13);
lean_dec(x_12);
lean_dec_ref(x_11);
lean_dec(x_10);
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
x_18 = lean_ctor_get(x_11, 3);
lean_inc(x_18);
lean_dec_ref(x_11);
x_19 = lean_nat_add(x_18, x_12);
lean_dec(x_12);
lean_dec(x_18);
x_20 = lean_nat_mod(x_19, x_10);
lean_dec(x_19);
x_21 = lean_nat_sub(x_10, x_20);
lean_dec(x_20);
x_22 = lean_nat_mod(x_21, x_10);
lean_dec(x_21);
x_23 = lean_nat_sub(x_15, x_16);
lean_dec(x_15);
x_24 = lean_nat_dec_le(x_22, x_23);
if (x_24 == 0)
{
lean_dec(x_23);
lean_dec(x_22);
lean_dec_ref(x_14);
lean_dec_ref(x_13);
lean_dec(x_10);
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
x_27 = lean_nat_div(x_26, x_10);
lean_dec(x_26);
x_28 = lean_unsigned_to_nat(1u);
x_29 = lean_nat_add(x_27, x_28);
lean_dec(x_27);
x_30 = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(x_30, 0, x_25);
lean_ctor_set(x_30, 1, x_29);
lean_ctor_set(x_30, 2, x_28);
x_31 = ((lean_object*)(lp_patchelf___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Patchelf_Elf_ClassView_PathVersionPlacement_repair_spec__0_spec__0___redArg___closed__0));
x_32 = lp_patchelf___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Patchelf_Elf_ClassView_PathVersionPlacement_repair_spec__0___redArg(x_10, x_22, x_1, x_2, x_9, x_8, x_3, x_14, x_13, x_4, x_30, x_31, x_25);
lean_dec_ref(x_30);
lean_dec_ref(x_14);
lean_dec_ref(x_2);
lean_dec(x_22);
lean_dec(x_10);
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
x_50 = lean_ctor_get(x_48, 2);
x_51 = lean_ctor_get(x_44, 1);
lean_inc(x_51);
lean_dec_ref(x_44);
x_52 = lean_ctor_get(x_48, 3);
x_53 = lean_ctor_get(x_50, 1);
x_54 = lean_nat_sub(x_51, x_47);
lean_dec(x_51);
x_55 = lean_nat_sub(x_53, x_52);
x_56 = lean_nat_dec_le(x_54, x_55);
if (x_56 == 0)
{
lean_dec(x_54);
x_8 = x_42;
x_9 = x_43;
x_10 = x_45;
x_11 = x_46;
x_12 = x_47;
x_13 = x_48;
x_14 = x_49;
x_15 = x_55;
goto block_41;
}
else
{
lean_dec(x_55);
x_8 = x_42;
x_9 = x_43;
x_10 = x_45;
x_11 = x_46;
x_12 = x_47;
x_13 = x_48;
x_14 = x_49;
x_15 = x_54;
goto block_41;
}
}
block_67:
{
if (lean_obj_tag(x_66) == 1)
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
return x_66;
}
else
{
lean_dec_ref(x_66);
x_42 = x_58;
x_43 = x_59;
x_44 = x_60;
x_45 = x_61;
x_46 = x_62;
x_47 = x_63;
x_48 = x_64;
x_49 = x_65;
goto block_57;
}
}
block_91:
{
lean_object* x_77; lean_object* x_78; 
x_77 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___closed__2));
x_78 = lp_patchelf_Patchelf_Elf_ClassView_need(x_76, x_77);
if (lean_obj_tag(x_78) == 0)
{
uint8_t x_79; 
lean_dec_ref(x_75);
lean_dec_ref(x_74);
lean_dec(x_73);
lean_dec_ref(x_72);
lean_dec(x_71);
lean_dec_ref(x_70);
lean_dec_ref(x_69);
lean_dec_ref(x_68);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_79 = !lean_is_exclusive(x_78);
if (x_79 == 0)
{
return x_78;
}
else
{
lean_object* x_80; lean_object* x_81; 
x_80 = lean_ctor_get(x_78, 0);
lean_inc(x_80);
lean_dec(x_78);
x_81 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_81, 0, x_80);
return x_81;
}
}
else
{
lean_object* x_82; lean_object* x_83; 
lean_dec_ref(x_78);
x_82 = lean_box(0);
lean_inc_ref(x_68);
lean_inc_ref(x_69);
x_83 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_plan(x_1, x_2, x_69, x_68, x_82);
if (lean_obj_tag(x_83) == 0)
{
lean_dec_ref(x_83);
x_42 = x_68;
x_43 = x_69;
x_44 = x_70;
x_45 = x_71;
x_46 = x_72;
x_47 = x_73;
x_48 = x_74;
x_49 = x_75;
goto block_57;
}
else
{
lean_object* x_84; lean_object* x_85; lean_object* x_86; uint8_t x_87; 
x_84 = lean_ctor_get(x_83, 0);
lean_inc(x_84);
lean_dec_ref(x_83);
x_85 = lean_ctor_get(x_84, 0);
lean_inc(x_85);
x_86 = lean_ctor_get(x_84, 1);
lean_inc(x_86);
lean_dec(x_84);
lean_inc_ref(x_1);
x_87 = lp_patchelf_Patchelf_Elf_StoredNeeded_instDecidableLicensed(x_1, x_85, x_86);
if (x_87 == 0)
{
x_42 = x_68;
x_43 = x_69;
x_44 = x_70;
x_45 = x_71;
x_46 = x_72;
x_47 = x_73;
x_48 = x_74;
x_49 = x_75;
goto block_57;
}
else
{
lean_object* x_88; 
lean_inc_ref(x_68);
lean_inc_ref(x_74);
lean_inc_ref(x_3);
x_88 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_writeAt(x_3, x_75, x_74, x_68, x_82);
if (lean_obj_tag(x_88) == 0)
{
x_58 = x_68;
x_59 = x_69;
x_60 = x_70;
x_61 = x_71;
x_62 = x_72;
x_63 = x_73;
x_64 = x_74;
x_65 = x_75;
x_66 = x_88;
goto block_67;
}
else
{
lean_object* x_89; lean_object* x_90; 
x_89 = lean_ctor_get(x_88, 0);
lean_inc(x_89);
lean_dec_ref(x_88);
lean_inc_ref(x_4);
x_90 = lean_apply_1(x_4, x_89);
x_58 = x_68;
x_59 = x_69;
x_60 = x_70;
x_61 = x_71;
x_62 = x_72;
x_63 = x_73;
x_64 = x_74;
x_65 = x_75;
x_66 = x_90;
goto block_67;
}
}
}
}
}
block_120:
{
lean_object* x_93; 
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_93 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_layout(x_1, x_2, x_92, x_5);
if (lean_obj_tag(x_93) == 0)
{
uint8_t x_94; 
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_94 = !lean_is_exclusive(x_93);
if (x_94 == 0)
{
return x_93;
}
else
{
lean_object* x_95; lean_object* x_96; 
x_95 = lean_ctor_get(x_93, 0);
lean_inc(x_95);
lean_dec(x_93);
x_96 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_96, 0, x_95);
return x_96;
}
}
else
{
lean_object* x_97; lean_object* x_98; 
x_97 = lean_ctor_get(x_93, 0);
lean_inc(x_97);
lean_dec_ref(x_93);
lean_inc_ref(x_3);
x_98 = lp_patchelf_Patchelf_Elf_ClassView_pathNameSource(x_3);
if (lean_obj_tag(x_98) == 0)
{
uint8_t x_99; 
lean_dec(x_97);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_99 = !lean_is_exclusive(x_98);
if (x_99 == 0)
{
return x_98;
}
else
{
lean_object* x_100; lean_object* x_101; 
x_100 = lean_ctor_get(x_98, 0);
lean_inc(x_100);
lean_dec(x_98);
x_101 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_101, 0, x_100);
return x_101;
}
}
else
{
lean_object* x_102; 
x_102 = lean_ctor_get(x_98, 0);
lean_inc(x_102);
lean_dec_ref(x_98);
if (lean_obj_tag(x_102) == 1)
{
lean_object* x_103; lean_object* x_104; lean_object* x_105; 
x_103 = lean_ctor_get(x_102, 0);
lean_inc(x_103);
lean_dec_ref(x_102);
x_104 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___closed__3));
lean_inc(x_103);
lean_inc_ref(x_3);
x_105 = lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_layout(x_3, x_103, x_92, x_104);
if (lean_obj_tag(x_105) == 0)
{
uint8_t x_106; 
lean_dec(x_103);
lean_dec(x_97);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_106 = !lean_is_exclusive(x_105);
if (x_106 == 0)
{
return x_105;
}
else
{
lean_object* x_107; lean_object* x_108; 
x_107 = lean_ctor_get(x_105, 0);
lean_inc(x_107);
lean_dec(x_105);
x_108 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_108, 0, x_107);
return x_108;
}
}
else
{
lean_object* x_109; lean_object* x_110; lean_object* x_111; lean_object* x_112; lean_object* x_113; lean_object* x_114; lean_object* x_115; uint8_t x_116; 
x_109 = lean_ctor_get(x_105, 0);
lean_inc(x_109);
lean_dec_ref(x_105);
x_110 = lean_ctor_get(x_97, 1);
lean_inc_ref(x_110);
x_111 = lean_ctor_get(x_97, 2);
lean_inc_ref(x_111);
x_112 = lean_ctor_get(x_97, 3);
lean_inc(x_112);
x_113 = lean_ctor_get(x_97, 5);
lean_inc_ref(x_113);
x_114 = lean_ctor_get(x_97, 6);
lean_inc(x_114);
x_115 = lean_ctor_get(x_109, 5);
lean_inc_ref(x_115);
lean_inc_ref(x_113);
x_116 = l_ByteArray_instBEq_beq(x_113, x_115);
if (x_116 == 0)
{
uint8_t x_117; 
x_117 = 1;
x_68 = x_113;
x_69 = x_97;
x_70 = x_111;
x_71 = x_114;
x_72 = x_110;
x_73 = x_112;
x_74 = x_109;
x_75 = x_103;
x_76 = x_117;
goto block_91;
}
else
{
uint8_t x_118; 
x_118 = 0;
x_68 = x_113;
x_69 = x_97;
x_70 = x_111;
x_71 = x_114;
x_72 = x_110;
x_73 = x_112;
x_74 = x_109;
x_75 = x_103;
x_76 = x_118;
goto block_91;
}
}
}
else
{
lean_object* x_119; 
lean_dec(x_102);
lean_dec(x_97);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
x_119 = ((lean_object*)(lp_patchelf_Patchelf_Elf_ClassView_PathVersionPlacement_repair___closed__5));
return x_119;
}
}
}
}
}
}
