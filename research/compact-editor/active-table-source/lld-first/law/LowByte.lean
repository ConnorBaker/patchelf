import LockedIndex
open Editor.StringPool

/-- The first fresh index that keeps the observed low byte of the old function word. -/
def LockedIndex.lowByte (baseSize word : Nat) := baseSize + (word % 256 + 256 - baseSize % 256) % 256

theorem LockedIndex.lowByteBudget {base name : ByteArray} {word capacity : Nat} (clean : 0 ∉ name.data) :
    (∃ i ≥ base.size, i % 256 = word % 256 ∧ ∃ out, out.size ≤ capacity ∧ lookup out i = .ok name ∧
      ∀ j old, lookup base j = .ok old → lookup out j = .ok old) ↔
      lowByte base.size word + name.size + 1 ≤ capacity := by
  unfold lowByte
  constructor
  · rintro ⟨i,start,residue,fit⟩
    have := (budget start clean).mp fit
    omega
  · intro fit
    exact ⟨_,by omega,by omega,(budget (by omega) clean).mpr fit⟩
