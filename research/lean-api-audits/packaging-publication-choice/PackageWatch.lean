import Patchelf.CLI.Flags
import ReferenceCover
import Apps
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace PackageWatch
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def scan (file key : ByteArray) : Bool :=
  (0...(file.size+1)).iter.any fun p =>
    p+32 ≤ file.size && file[p]? == key[0]? && file.extract p (p+32) == key

theorem scan_eq (file key : ByteArray) : scan file key = NixReference.query file key := by
  unfold scan
  rw [← Std.Iter.any_toList,Std.Rco.toList_iter,← List.range_eq_toList_rco]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,NixReference.query_true,NixReference.mem_starts]
  constructor
  · rintro ⟨p,_,⟨fit,_⟩,eq⟩
    exact ⟨p,fit,eq⟩
  · rintro ⟨p,fit,rfl⟩
    refine ⟨p,by omega,⟨fit,?_⟩,rfl⟩
    have h : 0 < (file.extract p (p+32)).size := by simp [ByteArray.size_extract,Nat.min_eq_left fit]
    simp only [getElem?_pos file p (show p < file.size by omega),getElem?_pos (file.extract p (p+32)) 0 h,ByteArray.getElem_extract]
    simp

/-- Expected reference membership and mapped bytes are independent caller requests. -/
def policy (key : ByteArray) (expected : Bool) (regions : Patchelf.Research.Apps.Request := []) : SetObservation :=
  fun file => do
    need (key.size == 32 && scan file key) "original registered reference missing"
    let observe := fun f => if regions.isEmpty then pure [] else Patchelf.Research.Apps.observe f regions
    let original ← observe file
    return fun out => do
      need ((← observe out) == original) "retained application bytes changed"
      need (scan out key == expected) "final Nix reference membership differs"

end PackageWatch
