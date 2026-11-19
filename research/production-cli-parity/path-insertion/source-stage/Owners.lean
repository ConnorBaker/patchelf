import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.SourceStage
open Elf ClassView

def FreeOwners (v : View) (src : ByteArray) (poolSection : Nat) : Prop :=
  ∀ s ∈ v.sections, s.kind = 2 ∨ s.kind = 11 →
    s.file.len % v.format.symbol.size = 0 ∧
    ∀ i : Fin (s.file.len/v.format.symbol.size),
      v.format.field src v.format.symbol (s.file.pos+i.val*v.format.symbol.size) .link ≠ poolSection

private theorem loop_id (l : List α) (b : β) (k : α → β → Except String (ForInStep β))
    (stay : ∀ i ∈ l, ∀ x, k i x = .ok (.yield x)) : forIn l b k = .ok b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [List.forIn_cons,stay i (by simp)]
    exact ih b (fun j h => stay j (by simp [h]))

/-- This source profile may contain nonempty SYMTAB and DYNSYM. All physical
    complete symbol records are inspected, including local section symbols. -/
theorem transport_free (v : View) (src previous : ByteArray) (m : Move)
    (source : FreeOwners v src m.index) : transportOwners v src previous #[m] = .ok previous := by
  unfold transportOwners
  simp only [bind_pure,← Array.forIn_toList]
  apply loop_id
  intro sec hs acc
  by_cases sym : sec.kind = 2 ∨ sec.kind = 11
  · obtain ⟨length,refs⟩ := source sec (by simpa using hs) sym
    have active : (sec.kind == 2 || sec.kind == 11) = true := by simpa using sym
    simp only [active,ite_true,length,beq_self_eq_true,need,pure_bind]
    have still (n : Nat) (k : Nat → ByteArray → Except String (ForInStep ByteArray))
        (stay : ∀ i < n, ∀ x, k i x = .ok (.yield x)) : forIn [:n] acc k = .ok acc := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact loop_id _ _ _ (fun i hi => stay i (by simpa [Std.Legacy.Range.size] using hi))
    rw [still]
    · rfl
    · intro i h x
      have miss : (m.index == v.format.field src v.format.symbol (sec.file.pos+i*v.format.symbol.size) .link) = false :=
        by exact beq_eq_false_iff_ne.mpr (Ne.symm (refs ⟨i,h⟩))
      simp [miss]; rfl
  · have inactive : (sec.kind == 2 || sec.kind == 11) = false := by simpa using sym
    simp [inactive]; rfl
