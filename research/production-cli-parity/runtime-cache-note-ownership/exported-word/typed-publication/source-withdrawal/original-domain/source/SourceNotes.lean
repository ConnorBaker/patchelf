import CertifiedPlan
namespace Patchelf.Research.CacheWord
open Elf Elf.ClassView Elf.StoredNeeded
private theorem tail {a : Except String α} {f : α → Except String β}
    (h : (a >>= f) = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | ok x => exact ⟨x,rfl,h⟩
  | error _ => contradiction
def changeGroups (ns : RoleNotes) : RoleNotes :=
  ns.map fun (pg,uses) => (pg,uses.map (List.map (List.map inactiveMeaning)))
theorem sourceGroups (h : plan src qs keys = .ok p) :
    ∃ old, roleNotes src = .ok old ∧ p.notes = changeGroups old := by
  unfold plan at h
  obtain ⟨_,_,h⟩ := tail h
  obtain ⟨_,_,h⟩ := tail h
  obtain ⟨⟨o,⟨r,t⟩⟩,_,h⟩ := tail h
  obtain ⟨_,_,h⟩ := tail h
  cases keys <;> dsimp only at h <;> obtain ⟨_,_,h⟩ := tail h
  all_goals
    obtain ⟨(_ | roles),_,h⟩ := tail h
    · exact nomatch (show Except.error "no registered original path" = Except.ok p from h)
    obtain ⟨old,source,h⟩ := tail h
    change Except.ok _ = Except.ok p at h
    injection h with h
    subst p
    exact ⟨old,source,rfl⟩

theorem certifiedGroups (h : certifiedPlan src qs keys = .ok r) :
    ∃ old, roleNotes src = .ok old ∧ r.val.notes = changeGroups old := by
  unfold certifiedPlan at h
  obtain ⟨p,planOK,h⟩ := tail h
  obtain ⟨⟨ns,actual⟩,_,h⟩ := tail h
  dsimp only at h
  split at h
  · cases h
    exact sourceGroups planOK
  · exact nomatch (show Except.error _ = Except.ok r from h)
end Patchelf.Research.CacheWord
#print axioms Patchelf.Research.CacheWord.sourceGroups
#print axioms Patchelf.Research.CacheWord.certifiedGroups
