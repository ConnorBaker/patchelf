import Certified
import Count
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage PackageRpath

private theorem noTags (h : Header) (rs : List Row) (none : ∀ row ∈ rs, row.1 ≠ 29) :
    Action.tagWords h rs = [] := by
  apply List.length_eq_zero_iff.mp
  rw [Action.writtenWords]
  simp only [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro r hr
  simpa using none r hr

theorem tagIdentity (q : Action.Resources src w) (none : ∀ row ∈ q.r.rows, row.1 ≠ 29) :
    ∃ out, Action.construct src w = .ok out ∧ out.val = src := by
  obtain ⟨out,ok,bytes⟩ := Action.fromOriginal q
  exact ⟨out,ok,by simpa [noTags _ _ none, emit] using bytes⟩

open PackageRpath.Stored in
theorem storedIdentity (r : Rights src [] mapped linked)
    (origin : Action.original src = .ok ⟨(),mapped,linked,r⟩)
    (idx : finalText r.rows = some cur) (none : ∀ row ∈ r.rows, row.1 ≠ 29)
    (name : (site r).names cur = some (w,w)) (allow : Enabled r (plan r (geometry r) keep cur cur)) :
    ∃ out, construct src w keep = .ok out ∧ out.val = src := by
  have pickCur : pick (site r) w cur (fun k => decide (Enabled r (plan r (geometry r) keep cur k))) = some cur := by
    simp [pick,Site.matchesWindows_eq,name,allow]
  obtain ⟨out,ok,bytes⟩ := chosenOutput r origin idx pickCur
  exact ⟨out,ok,by simpa [plan,geometry,noTags _ _ none,emit] using bytes⟩
#print axioms tagIdentity
#print axioms storedIdentity
