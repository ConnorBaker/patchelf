module
public import Patchelf
open Patchelf.Elf.ClassView
#check checkPathStringRoles_iff
#check RoleRequest.checked
#check checker_iff
#check instLawfulBEqPathRoleValue
#check instReflBEqPathRoleValue
#synth LawfulBEq (PathRoleValue ByteArray)
#synth ReflBEq (PathRoleValue ByteArray)
#synth LawfulBEq (PathRoleValue Nat)
#synth ReflBEq (PathRoleValue (Option Nat))
example : LawfulBEq PathRoleValue := inferInstance
example : ReflBEq PathRoleValue := inferInstance
