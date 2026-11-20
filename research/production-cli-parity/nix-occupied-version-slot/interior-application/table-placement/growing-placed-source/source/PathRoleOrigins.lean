import RowTrace
open Patchelf.Elf ClassView FixedOrigin.GrowingNames
namespace FixedOrigin.Normal
set_option linter.unusedSimpArgs false in
attribute [local irreducible] core pathNameSource in
theorem actualRows {src : ByteArray} {s : PathNameSource} (seen : pathNameSource src = .ok (some s)) :
    ∃ f, identify (src.extract 0 16) = .ok f ∧ view src = .ok s.view ∧
      (∀ r ∈ s.linked, RowTrace.SectionRead f (actual s.view f src) r) ∧
      ∀ w ∈ s.worlds, ∀ r ∈ w.2, RowTrace.RuntimeRead (actual s.view f src) r := by
  cases fv : identify (src.extract 0 16) with
  | error err => simp [pathNameSource,fv,bind,Except.bind,pure,Except.pure] at seen
  | ok f =>
    by_cases gate : eligible f src = true
    · unfold eligible at gate
      have absent : pathNameSource src = .ok none := by
        simp only [pathNameSource,fv,pure_bind,gate,↓reduceIte]
        rfl
      rw [absent] at seen; cases seen
    · have gate' : eligible f src = false := by simpa using gate
      cases vh : view src with
      | ok v =>
        rw [actual_core fv gate' vh] at seen
        obtain ⟨same,ls,rs⟩ := RowTrace.evidence v f src.size (actual v f src) _ seen _ rfl
        exact ⟨f,rfl,congrArg Except.ok same.symm,same ▸ ls,same ▸ rs⟩
      | error err =>
        unfold eligible at gate'
        have refused : pathNameSource src = .error err := by
          simp only [pathNameSource,fv,pure_bind,gate',Bool.false_eq_true,↓reduceIte,vh]
          rfl
        rw [refused] at seen; cases seen

theorem poolEvidence {src : ByteArray} {s : PathNameSource} (seen : pathNameSource src = .ok (some s))
    (i : Nat) (hi : i < s.worlds.length) (j : Nat) (hj : j < s.worlds[i].2.length) :
    ∃ va, s.view.mappedPool src s.worlds[i].2[j].layers s.worlds[i].2[j].rows = .ok (va,s.worlds[i].2[j].pool) := by
  obtain ⟨_,_,_,_,worlds⟩ := actualRows seen
  exact (worlds _ (List.getElem_mem hi) _ (List.getElem_mem hj)).2

end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.actualRows
