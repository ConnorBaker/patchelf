import Payload
import Read
open Patchelf Elf ClassView StoredNeeded
namespace SourceWindow
attribute [local instance] byteArrayLawfulBEq

private theorem visits (xs : List α) (f : α → PUnit → Except String (ForInStep PUnit))
    (ok : ∀ x ∈ xs, f x .unit = .ok (.yield .unit)) :
    forIn xs PUnit.unit f = .ok .unit := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,ok a (by simp)]
    exact ih (fun x hx => ok x (by simp [hx]))

abbrev Frozen (ds : InitialLoadTail.Demand) (v : View) (out : ByteArray) :=
  ∀ mode pairs, (mode,pairs) ∈ ds → ∃ ls pht, InitialLoadTail.activation v out mode = .ok (ls,pht) ∧
    ∀ span want, (span,want) ∈ pairs → objectPayload v out ls span = .ok want

theorem tail_retains (geometry : Frozen ds v out) : InitialLoadTail.retain ds v out = .ok () := by
  unfold InitialLoadTail.retain
  rw [visits]
  · rfl
  · rintro ⟨m,pairs⟩ h
    obtain ⟨ls,pht,act,payload⟩ := geometry m pairs h
    simp only [act,bind,Except.bind]
    rw [visits]
    · rfl
    · rintro ⟨s,w⟩ hw
      simp [payload s w hw,need]
      rfl

theorem activation_for (mode : ProgramTableUse) (h : Licensed src ws (programReads v)) :
    InitialLoadTail.activation v (emit src ws) mode = InitialLoadTail.activation v src mode := by
  have rows : (List.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
      (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    funext k
    have m : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
    exact DormantFrame.read_licensed src ws _ h _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨k,m,rfl⟩⟩) _
  simp only [InitialLoadTail.activation,activeWorlds,phtWorlds,rows,emit_size]

end SourceWindow
