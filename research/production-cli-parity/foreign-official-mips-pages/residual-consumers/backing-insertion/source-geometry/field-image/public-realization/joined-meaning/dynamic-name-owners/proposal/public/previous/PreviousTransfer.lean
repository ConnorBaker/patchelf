import Previous
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
namespace Previous
private theorem observedOK {x : Except String α} (h : x=.ok a) : observe x=.ok ⟨a,h⟩ := by cases h; rfl
private theorem peel {x : Except String α} {f : α → Except String β} (h : (x >>= f)=.ok b) :
    ∃ a, x=.ok a ∧ f a=.ok b := by cases x <;> first | contradiction | exact ⟨_,rfl,h⟩

theorem sourceReady (h : ready src raw page force=.ok x) :
    Growth.ready src raw page force=.ok x ∧ Legacy.scrub x.val.o.v src=.ok x.val.b := by
  have capture := h
  unfold ready at capture
  obtain ⟨⟨v,hv⟩,_,tail⟩ := peel capture
  obtain ⟨⟨b,hb⟩,_,_⟩ := peel tail
  have same := Legacy.scrubSame hb
  have agree : ready src raw page force=Growth.ready src raw page force := by
    unfold ready Growth.ready
    simp only [observedOK hv,observedOK hb,observedOK same,bind,Except.bind]
  refine ⟨agree ▸ h,?_⟩
  have viewEq := Except.ok.inj (hv.symm.trans x.val.original)
  cases viewEq
  have eq := Except.ok.inj (same.symm.trans x.val.scrub)
  cases eq
  exact hb

private def Reaches (x : Except String α) (y : Except String β) := ∀ a,x=.ok a → ∃ b,y=.ok b
private theorem seq (x : Except String α) (a : α → Except String β) (b : α → Except String γ)
    (h : ∀ t,Reaches (a t) (b t)) : Reaches (x >>= a) (x >>= b) := by
  intro v hv
  obtain ⟨t,ht,hr⟩ := peel hv
  simpa [ht,bind,Except.bind] using h t v hr

private theorem seqEvidence (why : String) (P : Prop) (i j : Decidable P)
    (a : PLift P → Except String α) (b : PLift P → Except String β)
    (h : ∀ t,Reaches (a t) (b t)) :
    Reaches (@evidence why P i >>= a) (@evidence why P j >>= b) := by
  cases Subsingleton.elim i j
  exact seq _ _ _ h

theorem roles (x : WithRefs src raw page force) (clean : Legacy.scrub x.val.o.v src=.ok x.val.b) :
    Reaches (originalRoles x) (Growth.originalRoles x) := by
  obtain ⟨rights,found⟩ := Legacy.namesTotal x clean
  unfold originalRoles Growth.originalRoles
  try dsimp only
  repeat' (apply seq; intro t; first | rcases t with ⟨_,_⟩ <;> dsimp only | cases t <;> dsimp only)
  apply seqEvidence
  intro a
  cases a
  try dsimp only
  apply seqEvidence
  intro a
  cases a
  try dsimp only
  apply seqEvidence
  intro a
  cases a
  try dsimp only
  simp only [found,bind,Except.bind,pure,Except.pure]
  intro _ _; exact ⟨_,rfl⟩

private theorem okPlan (h : Legacy.scrub v src=.ok b) : ∃ plan,Legacy.preflight v src=.ok plan := by
  obtain ⟨p,hp,_⟩ := peel h
  exact ⟨p,hp⟩

private theorem protection (h : Legacy.scrub v src=.ok b) :
    admitScrub v src rs=Growth.admitScrub v src rs := by
  obtain ⟨⟨a,reads⟩,hp⟩ := okPlan h
  have hq : Growth.preflight v src=.ok (a,reads) := Legacy.samePlan hp
  unfold admitScrub Growth.admitScrub
  have a₁ : observe (Legacy.preflight v src)=.ok ⟨(a,reads),hp⟩ := observedOK hp
  have a₂ : observe (Growth.preflight v src)=.ok ⟨(a,reads),hq⟩ := observedOK hq
  conv => lhs; arg 1; change observe _; rw [a₁]
  conv => rhs; arg 1; change observe _; rw [a₂]
  dsimp only [bind,Except.bind]
  repeat' split
  all_goals first | rfl | contradiction | (exfalso; apply_assumption; assumption)

private theorem reloc (x : WithRefs src raw page force) (clean : Legacy.scrub x.val.o.v src=.ok x.val.b) :
    Reaches (originalRel src x.val.b raw x.val.o x.val.refs page x.val.choice x.val.original x.val.scrub x.val.roles)
      (Growth.originalRel src x.val.b raw x.val.o x.val.refs page x.val.choice x.val.original x.val.scrub x.val.roles) := by
  unfold originalRel Growth.originalRel
  dsimp only
  apply seq; intro ⟨⟨base,rs⟩,old⟩
  apply seq; intro ⟨tab,seen⟩
  rw [protection clean]
  apply seq; intro ⟨c⟩
  apply seqEvidence; intro ⟨c₁⟩
  apply seqEvidence; intro ⟨c₂⟩
  apply seqEvidence; intro ⟨c₃⟩
  apply seqEvidence; intro ⟨c₄⟩
  intro _ _; exact ⟨_,rfl⟩


theorem file_survives (prior : file src raw page force=.ok bytes) :
    ∃ result, verifiedFile src raw page force=.ok result ∧ result.val=bytes := by
  unfold file at prior
  obtain ⟨x,hx,tail⟩ := peel prior
  obtain ⟨f,hf,tail⟩ := peel tail
  obtain ⟨obj,ho,tail⟩ := peel tail
  obtain ⟨vers,hv,tail⟩ := peel tail
  obtain ⟨rel,hr,em⟩ := peel tail
  obtain ⟨xr,clean⟩ := sourceReady hx
  obtain ⟨⟨⟨facts⟩,lift⟩,role⟩ := roles x clean f hf
  obtain ⟨⟨r⟩,relocOK⟩ := reloc x clean rel hr
  have q : ∃ q,qualifyPublic src raw page force=.ok q ∧ q.toReady=x.val := by
    unfold qualifyPublic qualifyOthers
    simp only [xr,role,ho,hv,relocOK,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨admitted,ha,he⟩ := q
  have planned := (realize admitted).property.1
  change admitted.toReady.choice.plan.emit=.ok (realize admitted).val at planned
  have ep := congrArg (fun z : Ready src raw page force => z.choice.plan.emit) he
  unfold verifiedFile
  simp only [ha,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,Except.ok.inj (planned.symm.trans (ep.trans em))⟩
end Previous
end Patchelf.Research.Growth

#print axioms Patchelf.Research.Growth.Previous.file_survives
