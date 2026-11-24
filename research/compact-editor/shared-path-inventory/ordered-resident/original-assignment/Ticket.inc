set_option maxHeartbeats 1000000
theorem assignment_complete (a : NameAssignment src req keep) (pr : hasProgram (Image.ps a.v) = true) :
    nameAssignment src req keep = .ok a := by
  obtain ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := a
  simp only [nameAssignment,witness_ok hi,bind,Except.bind,witness_ok hr,pr,Bool.true_or,
    require,ite_true,witness_ok hs,witness_ok hc,witness_ok hq,pure,Except.pure]

private abbrev Finish (src : ByteArray) (req : Request) (α : Type) :=
  ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh → (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) → Option α

private theorem atPlan (src : ByteArray) (req : Request) (finish : Finish src req α) (a : NameAssignment src req false)
    (pr : hasProgram (Image.ps a.v) = true) : withNames src req finish = oldWithNames src req finish := by
  have computed := assignment_complete a pr
  obtain ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := a
  by_cases empty : clean = []
  · subst clean
    change assign (format src) (Image.pool v) rs _ false = .ok (pool,tags) at hq
    simp only [withNames,oldWithNames,computed,acquire,witness_ok hi,witness_ok hr,witness_ok hs,witness_ok hc,
      witness_ok hq,Except.toOption,bind,Option.bind]
    rfl
  · simp only [withNames,oldWithNames,computed,acquire,witness_ok hi,witness_ok hr,witness_ok hs,witness_ok hc,
      Except.toOption,bind,Option.bind]
    simp [verified,empty]
    rfl
end Wheel

namespace Wheel
private def HasPlan (src : ByteArray) (req : Request) :=
  ∃ a : NameAssignment src req false, hasProgram (Image.ps a.v) = true

private theorem fromNew {α : Type} {src req} {finish : Finish src req α} {out : α} (h : withNames src req finish = some out) : HasPlan src req := by
  unfold withNames at h
  obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pr⟩,_,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨a,pr⟩

private theorem fromOld {α : Type} {src req} {finish : Finish src req α} {out : α} (h : oldWithNames src req finish = some out) : HasPlan src req := by
  unfold oldWithNames at h
  obtain ⟨⟨v,hi⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rs,hr⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pr⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  cases hit : rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) <;> simp only [hit] at h <;> try contradiction
  obtain ⟨⟨s,hs⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c,hc⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨empty⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨pool,tags⟩,hp⟩,_,_⟩ := Option.bind_eq_some_iff.mp h
  change c = [] at empty
  subst c
  exact ⟨⟨v,rs,s,[],pool,tags,hi,hr,hs,hc,hp⟩,pr⟩

theorem withNames_eq {α : Type} (src : ByteArray) (req : Request) (finish : Finish src req α) : withNames src req finish = oldWithNames src req finish := by
  by_cases ok : HasPlan src req
  · obtain ⟨a,pr⟩ := ok; exact atPlan src req finish a pr
  · cases curr : withNames src req finish with
    | some x => exact False.elim (ok (fromNew curr))
    | none =>
      cases oldResult : oldWithNames src req finish with
      | none => rfl
      | some x => exact False.elim (ok (fromOld oldResult))

#print axioms withNames_eq
end Wheel
