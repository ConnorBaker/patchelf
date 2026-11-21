import NoteMemoryView
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView StoredNeeded
namespace Mixed
private theorem unchanged (xs : List α) (f : α → β → Except String (ForInStep β)) (initial : β)
    (skip : ∀ x ∈ xs, f x initial = .ok (.yield initial)) : forIn xs initial f = .ok initial := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,skip _ (by simp)]
    exact ih (fun j hj => skip _ (by simp [hj]))

def unobserved (p : Segment) := !(0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff &&
    p.kind != 0x6474e551 && p.kind != 0x6474e552)

theorem os_empty (e : view src = .ok v) (none : v.segments.all unobserved = true) :
    osPathPayloads src = .ok #[] := by
  unfold osPathPayloads
  rw [e]; dsimp only [bind,Except.bind]
  rw [← Array.forIn_toList]
  have skip := Array.all_eq_true_iff_forall_mem.mp none
  rw [unchanged]
  · rfl
  · intro p hp
    have good := skip p (by simpa using hp)
    simp only [unobserved,Bool.not_eq_true'] at good
    simp only [good,Bool.false_eq_true,if_false]; rfl

def resources (src : ByteArray) (ws : Words) : Except String (PLift (
    (∃spans, (noRuntimeCache src.size).run src = .ok ((),spans) ∧
      (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),spans)) ∧
    osPathPayloads src = .ok #[] ∧ osPathPayloads (emit src ws) = .ok #[])) := do
  let ⟨f,idf⟩ ← marked (identify src)
  let ⟨v,read⟩ ← marked (view src)
  let ⟨((),ss),cache⟩ ← marked ((noRuntimeCache src.size).run src)
  if ok : Licensed src ws ss ∧ Licensed src ws (DormantFrame.footprint src f) ∧
      v.segments.all unobserved = true then
    have viewRet := (DormantFrame.view_emit_footprint src ws f idf ok.2.1).trans read
    have absent := (noRuntimeCache src.size).replay cache (dst := emit src ws)
      (fun s h => emit_read ok.1 h)
    return ⟨⟨⟨ss,cache,by simpa only [emit_size] using absent⟩,os_empty read ok.2.2,
      os_empty viewRet ok.2.2⟩⟩
  throw "source header, cache or program payload outside the fixed footprint"
end Mixed
