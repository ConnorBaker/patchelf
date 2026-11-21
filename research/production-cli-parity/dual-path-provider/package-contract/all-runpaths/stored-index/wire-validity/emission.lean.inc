
namespace PackageRpath.Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Action
theorem chosenOutput (r : Rights src [] old linkedOld) (origin : original src = .ok ⟨(),old,linkedOld,r⟩)
    (idx : finalText r.rows = some current)
    (selected : pick (site r) text current (fun j => decide (Enabled r (plan r (geometry r) keep current j))) = some k) :
    ∃ out, construct src text keep = .ok out ∧ out.val = emit src (plan r (geometry r) keep current k).words := by
  simp only [construct,origin,Bind.bind,Except.bind,require_ok idx,require_ok selected]
  refine ⟨_,rfl,?_⟩
  unfold finish
  have unbox {p q : Prop} {α : Type} (h : p ∧ q) (f : p → q → α) :
      And.casesOn h f = f h.1 h.2 := by cases h; rfl
  simp only [unbox]

end PackageRpath.Stored
