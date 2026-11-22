import TailFrame
open Patchelf Elf ClassView StoredNeeded LoadTail

namespace TailFrame

/-- `none` is a successful zero-fill origin. An inaccessible address fails in
    `initialOffset` before a key can be obtained. -/
def valueAt (file : Nat → UInt8) (origin : Option Nat) := origin.elim 0 file

private theorem prospect_origin (e : initialOffset ls b.size x = .ok k) :
    prospect b ws ls x = .ok (valueAt (fun i => (byteAt b ws i).getD 0) k) := by
  simp only [prospect, e, bind, Except.bind]
  cases k <;> rfl

/-- Exactly the per-byte premise of TailFrame.Resources.bytes. -/
theorem resource_iff (old : point src prior x = .ok v)
    (e : initialOffset ls b.size x = .ok k) :
    sameByte (point src prior x) (prospect b ws ls x) = true ↔
      valueAt (fun i => (byteAt b ws i).getD 0) k = v := by
  rw [old, prospect_origin e]; exact beq_iff_eq.trans eq_comm

theorem readAt_origin (h : ModeVirtual.HeaderSource b ws)
    (w : world b m 4096 = .ok (v, ls, p))
    (e : initialOffset ls b.size x = .ok k) :
    readAt (emit b ws) m x =
      .ok (valueAt (fun i => (byteAt b ws i).getD 0) k) := by
  simp only [readAt, world_frame h, w, bind, Except.bind, point_frame, prospect_origin e]

theorem finite_assignment (xs : List (Option Nat × UInt8)) :
    (∃ file, ∀ p ∈ xs, valueAt file p.1 = p.2) ↔
      ((∀ p ∈ xs, ∀ q ∈ xs, p.1 = q.1 → p.2 = q.2) ∧
       (∀ v, (none, v) ∈ xs → v = 0)) := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨fun p hp q hq e => (h p hp).symm.trans ((congrArg (valueAt f) e).trans (h q hq)),
      fun v hv => (h _ hv).symm⟩
  · rintro ⟨hc, hz⟩
    refine ⟨fun i => (xs.lookup (some i)).getD 0, ?_⟩
    rintro ⟨_ | i, v⟩ hp
    · exact (hz _ hp).symm
    · cases h : xs.lookup (some i) with
      | none => exact False.elim (by simpa using (List.lookup_eq_none_iff.mp h _ hp))
      | some b =>
        obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
        have hb : (some i, b) ∈ xs := by simp [eq]
        simpa [valueAt, h] using hc _ hb _ hp rfl

end TailFrame
#print axioms TailFrame.readAt_origin
#print axioms TailFrame.finite_assignment
#print axioms TailFrame.resource_iff
