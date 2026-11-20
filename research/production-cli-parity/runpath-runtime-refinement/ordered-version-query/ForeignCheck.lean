import Patchelf.Elf.NeededReplacement

namespace Patchelf.Research.HashReach
open Patchelf.Elf Patchelf.Elf.NeededReplacement

private theorem bound_ok {x : Except String α} {k : α → Except String β} {y : β} :
    (x >>= k) = .ok y ↔ ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x <;> simp [bind, Except.bind]

private theorem foreignNames {v : ClassView.View} (read : ClassView.view src = .ok v)
    (machine : v.linuxI386 src = true) (h : checkForeignNames src dst pairs = .ok ()) :
    MappedRequirements.check src dst pairs = .ok () := by
  unfold checkForeignNames at h
  simp only [read, machine, if_true, bound_ok, Except.ok.injEq, exists_eq_left'] at h
  obtain ⟨_,_,_,_,_,_,tail⟩ := h
  split at tail
  · exact tail
  · contradiction

private theorem finished (h : finishForeign src candidate pairs = .ok dst) :
    checkForeignNames src dst pairs = .ok () := by
  unfold finishForeign at h
  split at h
  next good => cases h; exact good
  next why bad =>
    obtain ⟨fixed,_,run⟩ := bound_ok.mp h
    split at run
    next => contradiction
    next =>
      simp only [pure_bind, bound_ok] at run
      obtain ⟨_,_,_,_,_,_,_,names,last⟩ := run
      cases last
      exact names

theorem foreignReplace_checked {v : ClassView.View} (read : ClassView.view src = .ok v)
    (machine : v.linuxI386 src = true) (h : foreignReplace src pairs page = .ok dst) :
    MappedRequirements.check src dst pairs = .ok () := by
  apply foreignNames read machine
  let stored := do
    let bytes ← foreignStored src pairs
    retainForeignOperands src bytes
    finishForeign src bytes pairs
  unfold foreignReplace at h
  cases e : stored with
  | ok out =>
    dsimp only [stored] at e
    simp only [e] at h
    cases h
    obtain ⟨_,_,t⟩ := bound_ok.mp e
    exact finished (bound_ok.mp t).choose_spec.2
  | error why =>
    dsimp only [stored] at e
    simp only [e] at h
    obtain ⟨v',read',run⟩ := bound_ok.mp h
    cases Except.ok.inj (read.symm.trans read')
    simp only [machine, if_true, pure_bind] at run
    obtain ⟨_,_,run⟩ := bound_ok.mp run
    obtain ⟨⟨_,_⟩,_,run⟩ := bound_ok.mp run
    obtain ⟨_,_,run⟩ := bound_ok.mp run
    split at run
    case h_3 => cases run
    case' h_2 => obtain ⟨_,_,run⟩ := bound_ok.mp run
    all_goals
      obtain ⟨_,_,run⟩ := bound_ok.mp run
      obtain ⟨_,finish,run⟩ := bound_ok.mp run
      obtain ⟨_,_,last⟩ := bound_ok.mp run
      cases last
      exact finished finish

#print axioms foreignReplace_checked
end Patchelf.Research.HashReach
