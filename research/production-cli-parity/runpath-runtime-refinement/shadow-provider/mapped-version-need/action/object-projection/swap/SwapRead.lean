import SwapCore
import Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.MappedRequirements
deriving instance ReflBEq, LawfulBEq for ClassView.Span
deriving instance ReflBEq, LawfulBEq for MappedVersym.Lookup
deriving instance ReflBEq, LawfulBEq for VersionReference.Request
deriving instance ReflBEq, LawfulBEq for VersionReference.Binding

theorem applied_check (s : Source) (h : checkElected (some s) dst p = .ok ()) :
    ∃ t, elect dst = .ok (some t) ∧ applyRename p (s.meaning []) = t.meaning [] := by
  cases ht : elect dst with
  | error e => simp [checkElected,ht,Bind.bind,Except.bind] at h
  | ok t =>
    cases t with
    | none => simp [checkElected,ht,Bind.bind,Except.bind,throw] at h
    | some t =>
      refine ⟨t,rfl,?_⟩
      rw [check_action s t ht] at h
      apply Classical.byContradiction
      intro unequal
      simp [ClassView.need,beq_false_of_ne unequal,throw] at h

theorem double_swap_file_meaning (hs : elect src = .ok (some s))
    (first : NeededReplacement.checkForeignNames src mid [(a,b),(b,a)] = .ok ())
    (second : NeededReplacement.checkForeignNames mid dst [(a,b),(b,a)] = .ok ()) :
    ∃ t, elect dst = .ok (some t) ∧ t.meaning [] = s.meaning [] := by
  simp only [NeededReplacement.checkForeignNames,hs,Bind.bind,Except.bind] at first
  obtain ⟨m,hm,em⟩ := applied_check _ first
  simp only [NeededReplacement.checkForeignNames,hm,Bind.bind,Except.bind] at second
  obtain ⟨t,ht,et⟩ := applied_check _ second
  exact ⟨t,ht,by rw [← et, ← em,value_swap_twice]⟩

end Patchelf.Elf.MappedRequirements
#print axioms Patchelf.Elf.MappedRequirements.double_swap_file_meaning
