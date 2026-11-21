import Previous
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
namespace Previous
private theorem observedOK {x : Except String α} (h : x=.ok a) : observe x=.ok ⟨a,h⟩ := by cases h; rfl
private theorem peel {x : Except String α} {f : α → Except String β} (h : (x >>= f)=.ok b) :
    ∃ a, x=.ok a ∧ f a=.ok b := by cases x <;> first | contradiction | exact ⟨_,rfl,h⟩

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

private theorem sourceReady (h : Growth.ready src raw page force=.ok x) :
    ready src raw page force=.ok x := by
  have hv := x.val.original
  have hs : Legacy.scrub x.val.o.v src=.ok x.val.b := (scrub_requires _ _).symm.trans x.val.scrub
  unfold ready Growth.ready at *
  simpa only [observedOK hv,observedOK hs,observedOK x.val.scrub,bind,Except.bind] using h

private theorem roles (x : WithRefs src raw page force) : Reaches (Growth.originalRoles x) (originalRoles x) := by
  unfold originalRoles Growth.originalRoles
  dsimp only
  apply seq; intro ⟨_,_⟩
  apply seq; intro ⟨_,_⟩
  apply seqEvidence; intro ⟨_⟩
  apply seqEvidence; intro ⟨_⟩
  apply seqEvidence; intro ⟨_⟩
  intro _ _; exact ⟨_,rfl⟩

private theorem protection : Growth.admitScrub v src rs=admitScrub v src rs := by
  unfold Growth.admitScrub admitScrub
  apply bind_congr; intro ⟨⟨a,reads⟩,hp⟩
  dsimp only
  repeat' split
  all_goals first | rfl | contradiction | (exfalso; apply_assumption; assumption)

private theorem reloc (x : WithRefs src raw page force) :
    Reaches (Growth.originalRel src x.val.b raw x.val.o x.val.refs page x.val.choice x.val.original x.val.scrub x.val.roles)
      (originalRel src x.val.b raw x.val.o x.val.refs page x.val.choice x.val.original x.val.scrub x.val.roles) := by
  unfold originalRel Growth.originalRel
  dsimp only
  apply seq; intro ⟨⟨base,rs⟩,old⟩
  apply seq; intro ⟨tab,seen⟩
  rw [protection]
  apply seq; intro ⟨c⟩
  apply seqEvidence; intro ⟨c₁⟩
  apply seqEvidence; intro ⟨c₂⟩
  apply seqEvidence; intro ⟨c₃⟩
  apply seqEvidence; intro ⟨c₄⟩
  intro _ _; exact ⟨_,rfl⟩

set_option maxHeartbeats 1000000 in
theorem from_verifiedFile (h : verifiedFile src raw page force=.ok out) :
    file src raw page force=.ok out.val := by
  unfold verifiedFile at h
  obtain ⟨q,hq,actual⟩ := peel h
  have eq := congrArg Subtype.val (Except.ok.inj actual)
  unfold qualifyPublic at hq
  obtain ⟨x,hx,r⟩ := peel hq
  obtain ⟨⟨facts⟩,hf,r⟩ := peel r
  unfold qualifyOthers at r
  obtain ⟨obj,ho,r⟩ := peel r
  obtain ⟨vers,hv,r⟩ := peel r
  obtain ⟨⟨rel⟩,hr,last⟩ := peel r
  have qr := (congrArg Qualified.toReady (Except.ok.inj last)).symm
  have ep := congrArg (fun z : Ready src raw page force => z.choice.plan.emit) qr
  obtain ⟨f,hff⟩ := roles x _ hf
  obtain ⟨t,htt⟩ := reloc x _ hr
  unfold file
  simp only [sourceReady hx,hff,ho,hv,htt,bind,Except.bind]
  exact ep.symm.trans ((realize q).property.1.trans (congrArg Except.ok eq))
end Previous
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.Previous.from_verifiedFile
