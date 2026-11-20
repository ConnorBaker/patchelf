import SymbolRights
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
set_option linter.unusedSimpArgs false
namespace Patchelf.Research.ForceRole
theorem symbolRef_iff {src xs ys pool i j} :
    SymbolRef src xs ys pool i j ↔
      ∃ name, atName (poolCells src xs pool) i = .ok name ∧ atName (poolCells src ys pool) j = .ok name := by
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨hi,hj,v,left,right⟩)
    · exact ⟨none,rfl,rfl⟩
    · exact ⟨some v,by simp [atName,hi,left.lookup,pure,Except.pure,bind,Except.bind],
        by simp [atName,hj,right.lookup,pure,Except.pure,bind,Except.bind]⟩
  · rintro ⟨name,old,new⟩
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact Or.inl ⟨hi,hj⟩
    · subst i
      have e : none=name := Except.ok.inj old
      subst name
      cases h : (StringTable.mk (poolCells src ys pool)).lookup j <;> simp [atName,hj,h,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at new
    · subst j
      have e : none=name := Except.ok.inj new
      subst name
      cases h : (StringTable.mk (poolCells src xs pool)).lookup i <;> simp [atName,hi,h,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at old
    · cases h : (StringTable.mk (poolCells src xs pool)).lookup i with
      | none => simp [atName,hi,h,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at old
      | some a =>
        cases k : (StringTable.mk (poolCells src ys pool)).lookup j with
        | none => simp [atName,hj,k,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at new
        | some b =>
          simp [atName,hi,h,bind,Except.bind,pure,Except.pure] at old
          simp [atName,hj,k,bind,Except.bind,pure,Except.pure] at new
          have e := Option.some.inj (old.trans new.symm)
          subst b
          exact Or.inr ⟨hi,hj,a,spelling_of_lookup h,spelling_of_lookup k⟩
end Patchelf.Research.ForceRole
#print axioms Patchelf.Research.ForceRole.symbolRef_iff
