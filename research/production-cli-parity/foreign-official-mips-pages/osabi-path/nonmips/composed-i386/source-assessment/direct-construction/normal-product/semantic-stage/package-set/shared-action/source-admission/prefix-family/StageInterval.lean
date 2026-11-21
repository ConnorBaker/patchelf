import OwnersEq
import PrefixAcquired
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites PoolAppend
namespace PrefixFamily
set_option linter.unusedSimpArgs false
set_option smartUnfolding false

private theorem smaller {s : Schema} {base limit : Nat} {slot : Slot} {x y : Nat}
    (fit : Fits s base limit slot y) (le : x≤y) : Fits s base limit slot x :=
  ⟨fit.1,fit.2.1,Nat.lt_of_le_of_lt le fit.2.2⟩

/-- The largest size and tag bound the four DYNAMIC writes.
    The symbol-table read selects original owners, independently of all new string contents. -/
structure Cells (o : Source src old) (limit tab sz stop : Nat) where
  fields : FitsAll ((stringFields (o.base tab) (o.base sz) (o.base stop)
    o.move.addr (o.pool.file.len+limit+1) 29 o.pool.file.len).map (ScheduleStudy.origin o.v.format)) src.size
  owned : ∃ ws, SymbolOwners.selections o.v src #[o.move]=.ok ws

theorem stage_at (o : Source src old) (h : Interval o limit) (c : Cells o limit tab sz stop)
    (text : ByteArray) (len : text.size≤limit) (tag : Nat) (mode : tag=15 ∨ tag=29) :
    ∃ s, (atText o text).computedStage 4096 tab sz stop tag=.ok s ∧ s.delta=4096 := by
  let t := atText o text
  obtain ⟨p,got,d⟩ := prefix_at o h text len
  have dbl : (o.pool.file.bytes src).size=o.pool.file.len := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left h.pool]; omega
  have textSize : t.move.payload.size≤o.pool.file.len+limit+1 := by
    simp [t,atText,Source.move,ByteArray.size_push,dbl]; omega
  have fit : FitsAll ((t.dynamicFields tab sz stop tag).map (ScheduleStudy.origin t.v.format)) src.size := by
    have old := c.fields
    simp [FitsAll,Source.dynamicFields,Source.base,stringFields,ScheduleStudy.origin] at old ⊢
    exact ⟨old.1,smaller old.2.1 textSize,smaller old.2.2.1 (by omega),old.2.2.2⟩
  obtain ⟨ws,read⟩ := c.owned
  have own := (owners o text).trans read
  change ∃ s, t.computedStage 4096 tab sz stop tag=.ok s ∧ s.delta=4096
  unfold Source.computedStage
  rw [got]
  dsimp only [bind,Except.bind]
  unfold FitsAll at fit
  rw [if_pos fit]
  erw [own]
  exact ⟨_,rfl,d⟩
end PrefixFamily
#print axioms PrefixFamily.stage_at
