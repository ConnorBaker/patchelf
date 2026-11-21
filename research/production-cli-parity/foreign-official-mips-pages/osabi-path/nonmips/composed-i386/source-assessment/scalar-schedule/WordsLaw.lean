import SharedFields
import RoomWords
open Patchelf Elf ClassView StoredNeeded
open Patchelf.Research.Growth Patchelf.Research.ProductionInsertion Patchelf.Research.ClassWrites
namespace ScheduleStudy
def origin (f : Format) (x : Nat × Slot × Nat) : Origin :=
  ⟨f.dynamic,x.1,x.2.1,x.2.2⟩

private theorem sameFold (f : Format) (xs : List (Nat × Slot × Nat)) (src : ByteArray) :
    forIn (xs.map (origin f)) src (PoolAppend.update f 0 0) = applyStringFields f src xs := by
  induction xs generalizing src with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨base,slot,n⟩
    simp only [List.map_cons,List.forIn_cons,PoolAppend.update,origin,Nat.zero_le,if_true,Nat.add_zero]
    unfold applyStringFields
    simp only [List.foldlM_cons]
    cases e : f.put src f.dynamic base slot n with
    | error err => rfl
    | ok out => exact ih out

theorem fields_emit (f : Format) (src : ByteArray) (xs : List (Nat × Slot × Nat))
    (fit : ∀ o ∈ xs.map (origin f), Fits o.schema o.base src.size o.slot o.value) :
    applyStringFields f src xs = .ok (emit src (PoolAppend.schedule f 0 0 (xs.map (origin f)))) := by
  rw [←sameFold]
  apply PoolAppend.writes
  simpa using fun o ho (_ : 0 ≤ o.value) => fit o ho
end ScheduleStudy
