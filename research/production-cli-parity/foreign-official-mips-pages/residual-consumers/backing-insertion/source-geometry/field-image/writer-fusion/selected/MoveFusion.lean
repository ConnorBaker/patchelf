import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion.Selected
/-- The original inline move, not a simultaneous assignment interpretation. -/
def oldMove (v : View) (source target : ByteArray) (m : Move) (ds : Nat) (pi : Option Nat) : Except String ByteArray := do
  let f := v.format
  let mut out := target
  for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.fileSize,m.file.len)] do
    out ← f.put out f.sectionTable (v.shBase m.index) slot value
  if m.index != ds then
    let some i := pi | throw "missing interpreter owner"
    let paddr := f.field source f.program (v.phBase i) .physicalAddress
    for (slot,value) in [(Slot.offset,m.file.pos),(.address,m.addr),(.physicalAddress,if paddr == 0 then 0 else m.addr),
        (.fileSize,m.file.len),(.memorySize,m.file.len)] do
      out ← f.put out f.program (v.phBase i) slot value
  return out

theorem pool_move (v : View) (source target : ByteArray) (m : Move) (ds : Nat)
    (owner : m.index=ds) :
    oldMove v source target m ds none = writeMove v source target m none := by
  simp only [oldMove,writeMove,owner,bne_self_eq_false,Bool.false_eq_true,ite_false]

/-- Copy installation still copies move payloads, after optional gap insertion. -/
theorem install (base : ByteArray) (cut advance : Nat) (moves : Array Move) :
    installMoves base cut advance moves =
      moves.foldl (fun out m => m.payload.copySlice 0 out m.file.pos m.file.len)
        (if advance != 0 then base.extract 0 cut ++ ByteArray.mk (Array.replicate advance 0) ++ base.extract cut base.size else base) := by
  unfold installMoves
  simp only [Id.run]
  split <;> simp only [pure_bind,Array.forIn_pure_yield_eq_foldl,bind_pure] <;> rfl
end Patchelf.Research.FieldFusion.Selected
#print axioms Patchelf.Research.FieldFusion.Selected.pool_move
#print axioms Patchelf.Research.FieldFusion.Selected.install
