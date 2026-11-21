import DirectRights
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion PoolAppend
namespace PrefixFamily
private theorem boundOK {α β : Type} {r : Except String α} {k : α → Except String β} {b : β}
    (h : (r >>= k) = .ok b) : ∃ a, r=.ok a ∧ k a=.ok b := by
  cases e : r with
  | error why => simp [e,bind,Except.bind] at h
  | ok a => exact ⟨a,rfl,by simpa only [e,bind,Except.bind] using h⟩

theorem prepared_stage {o : Source src raw} {q : Prepared o tag page} (h : o.prepare tag page=.ok q) :
    o.computedStage page q.tab q.sizeRow o.ids.size tag=.ok q.stage := by
  unfold Source.prepare at h
  repeat' first | obtain ⟨_,_,h⟩ := boundOK h | split at h
  cases h
  assumption

theorem scheduled {o : Source src raw} {q : Prepared o tag page} (h : o.prepare tag page=.ok q) :
    ∃ owner, SymbolOwners.selections o.v src #[o.move]=.ok owner ∧
      q.stage.words=owner++o.dynamicWords q.tab q.sizeRow o.ids.size tag++o.words q.stage.delta := by
  have got := prepared_stage h
  unfold Source.computedStage at got
  obtain ⟨pref,_,got⟩ := boundOK got
  dsimp only at got
  split at got
  · obtain ⟨xs,he,got⟩ := boundOK got
    injection got with eq
    rw [←eq]
    exact ⟨xs,he,rfl⟩
  · contradiction
end PrefixFamily
#print axioms PrefixFamily.scheduled
