import HeaderResource
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck
private theorem set_same (src : ByteArray) (fit : 7<src.size) : src.set! 7 src[7]! = src := by
 cases src with
 | mk a =>
  change 7<a.size at fit
  rw [getElem!_pos (ByteArray.mk a) 7 fit]
  change ByteArray.mk (a.set! 7 a[7]) = ByteArray.mk a
  simp [Array.set!,Array.setIfInBounds,fit]

def permitted (c : Resource src code) : Except String (PLift
    (setClassOsAbi c.v src code=.ok (src.set! 7 code))) := do
 if keep : (!c.v.pht.overlaps ⟨7,1⟩ && !c.v.sht.overlaps ⟨7,1⟩ && c.v.exclusive ⟨7,1⟩)=true then
  return ⟨by
   by_cases same : code=src[7]!
   · simp only [setClassOsAbi,same,beq_self_eq_true,ite_true,set_same src c.fit]
     rfl
   · simp [setClassOsAbi,same,keep,need]
     rfl⟩
 throw "OSABI overlaps original physical metadata"
end OsAbiCheck
#print axioms OsAbiCheck.permitted
