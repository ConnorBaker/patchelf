import Rows
set_option maxHeartbeats 200000
namespace ElfDenotation.WholeRootIntegration.ColumnFrame
open Growth Growth.FormatSpec ScalarDescriptionProbe
/-- Permissions name positional columns, so duplicate slot labels are harmless. -/
def Agree : (schema : Schema) → (Nat → Bool) → Schema.Values schema → Schema.Values schema → Prop
  | [],_,_,_ => True
  | (_,_)::rest,allowed,old,fresh =>
    (allowed 0 = false → old.1 = fresh.1) ∧ Agree rest (fun i => allowed (i+1)) old.2 fresh.2
def Outside : Schema → (Nat → Bool) → Nat → Prop
  | [],_,_ => True
  | (_,width)::rest,allowed,index =>
    (index < width → allowed 0 = false) ∧
    (width ≤ index → Outside rest (fun i => allowed (i+1)) (index-width))
private theorem encoded_head (order : ByteOrder) (slot : Slot) (width : Nat) (rest : Schema)
    (v : Schema.Values ((slot,width)::rest)) :
    (fun i : Fin width => (Schema.interpret order ((slot,width)::rest)).symm v
      ⟨i.val,by have := i.isLt; change i.val < width+rowSize rest; omega⟩) =
      (scalar order width).symm v.1 := by
  apply (scalar order width).injective
  have observed := Schema.interpret_head order slot width rest
    ((Schema.interpret order ((slot,width)::rest)).symm v)
  rw [Schema.values_roundtrip] at observed
  simpa only [Equiv.apply_symm_apply] using observed.symm
private theorem encoded_tail (order : ByteOrder) (slot : Slot) (width : Nat) (rest : Schema)
    (v : Schema.Values ((slot,width)::rest)) :
    (fun i : Fin (rowSize rest) => (Schema.interpret order ((slot,width)::rest)).symm v
      ⟨width+i.val,by have := i.isLt; change width+i.val < width+rowSize rest; omega⟩) =
      (Schema.interpret order rest).symm v.2 := by
  apply (Schema.interpret order rest).injective
  have observed := Schema.interpret_tail order slot width rest
    ((Schema.interpret order ((slot,width)::rest)).symm v)
  rw [Schema.values_roundtrip] at observed
  simpa only [Equiv.apply_symm_apply] using observed.symm
/-- The canonical schema inverse changes bytes only in allowed positional columns. -/
theorem wire_frame (order : ByteOrder) (schema : Schema) (allowed : Nat → Bool)
    (old fresh : Schema.Values schema) (columns : Agree schema allowed old fresh)
    (index : Fin (rowSize schema)) (outside : Outside schema allowed index.val) :
    (Schema.interpret order schema).symm fresh index =
      (Schema.interpret order schema).symm old index := by
  induction schema generalizing allowed with
  | nil => exact Fin.elim0 index
  | cons field rest ih =>
    rcases field with ⟨slot,width⟩
    by_cases head : index.val < width
    · have same := columns.1 (outside.1 head)
      have left := congrFun (encoded_head order slot width rest fresh) ⟨index.val,head⟩
      have right := congrFun (encoded_head order slot width rest old) ⟨index.val,head⟩
      rw [same] at right
      exact left.trans right.symm
    · let tail : Fin (rowSize rest) := ⟨index.val-width,by
        have bound := index.isLt
        change index.val < width+rowSize rest at bound
        omega⟩
      have same := ih (fun i => allowed (i+1)) old.2 fresh.2 columns.2 tail (outside.2 (by omega))
      have left := congrFun (encoded_tail order slot width rest fresh) tail
      have right := congrFun (encoded_tail order slot width rest old) tail
      have position : width+tail.val = index.val := by dsimp [tail]; omega
      simpa only [position] using left.trans (same.trans right.symm)
#print axioms wire_frame
end ElfDenotation.WholeRootIntegration.ColumnFrame
