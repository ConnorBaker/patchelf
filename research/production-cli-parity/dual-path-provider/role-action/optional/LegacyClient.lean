import Patchelf.Elf.PathRoleRequest
open Patchelf.Elf.ClassView
example (r : PathRoleValue) : StringRefs := r.retained
example (r : PathRoleValue) (names : List (ByteArray × ByteArray)) : PathRoleValue := r.request none names
example (r : PathRoleValue (Option ByteArray)) : r.retained = (r.setPath 29 none false).retained := rfl
example : LawfulBEq PathRoleValue := instLawfulBEqPathRoleValue
example : ReflBEq PathRoleValue := instReflBEqPathRoleValue
