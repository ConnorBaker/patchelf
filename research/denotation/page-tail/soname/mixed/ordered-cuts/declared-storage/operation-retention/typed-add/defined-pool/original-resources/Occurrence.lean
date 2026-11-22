import Patchelf.Elf.VersionDefinitions
open Patchelf Elf ClassView
namespace DefinedPool

/-- Map a successful ordered traversal again when all individual returned
occurrences retain their referents. Duplicate indices remain duplicate. -/
private theorem mapRetained {f g : α → Except ε β} (xs : List α)
    (seen : xs.mapM f=.ok ys) (retain : ∀ y ∈ ys, ∀ x, f x=.ok y → g x=.ok y) :
    xs.mapM g=.ok ys := by
  induction xs generalizing ys with
  | nil => exact seen
  | cons x xs ih =>
    rw [List.mapM_cons] at seen ⊢
    cases fx : f x <;> simp [fx,bind,Except.bind] at seen
    next y =>
      cases tail : xs.mapM f <;> simp [tail,pure,Except.pure] at seen
      next rest =>
        subst ys
        rw [retain y List.mem_cons_self x fx,ih tail (fun z hz => retain z (List.mem_cons_of_mem _ hz))]
        rfl

theorem retainedNames (seen : definitionNames f bytes count old=.ok names)
    (keep : ∀ x ∈ names, old.lookup x.1=some x.2 → newPool.lookup x.1=some x.2) :
    definitionNames f bytes count newPool=.ok names := by
  simp only [definitionNames,Array.mapM_eq_mapM_toList,bind,Except.bind] at seen ⊢
  cases offsets : definitionOffsets f bytes count <;> simp only [offsets] at seen ⊢
  · contradiction
  next ks =>
    cases values : ks.toList.mapM (definitionName old) <;> simp [values,Functor.map,Except.map] at seen
    next ns =>
      subst names
      rw [mapRetained _ values (fun ⟨j,n⟩ hn i entry => by
        cases h : old.lookup i <;> simp_all [definitionName,pure,Except.pure]
        rw [keep _ _ hn h])]
      rfl
end DefinedPool
