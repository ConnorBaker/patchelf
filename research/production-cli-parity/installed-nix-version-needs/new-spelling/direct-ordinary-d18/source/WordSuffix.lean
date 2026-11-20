import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace DirectFitting

/-- A longer assignment that repeats the source suffix has exactly the shorter assignment's bytes. -/
theorem same_suffix (src long short : ByteArray) (pos n m : Nat)
    (bound : pos+long.size ≤ src.size) (order : short.size ≤ long.size)
    (same : long = short ++ src.extract (pos+short.size) (pos+long.size)) :
    emit src [(⟨pos,n⟩,long)] = emit src [(⟨pos,m⟩,short)] := by
  have bl : min long.size (src.size-pos) = long.size := Nat.min_eq_left (by omega)
  have bs : min short.size (src.size-pos) = short.size := Nat.min_eq_left (by omega)
  simp only [emit,List.foldr_cons,List.foldr_nil,oneCopy,bl,bs,ByteArray.copySlice_eq_append,Nat.zero_add,
    ByteArray.extract_zero_size]
  change src.extract 0 pos ++ long ++ src.extract (pos + min long.size (long.size - 0)) src.size =
    src.extract 0 pos ++ short ++ src.extract (pos + min short.size (short.size - 0)) src.size
  simp only [Nat.sub_zero,Nat.min_self]
  conv => lhs; arg 1; arg 2; rw [same]
  simp only [ByteArray.append_assoc]
  rw [← ByteArray.extract_eq_extract_append_extract]
  all_goals omega
end DirectFitting
#print axioms DirectFitting.same_suffix
