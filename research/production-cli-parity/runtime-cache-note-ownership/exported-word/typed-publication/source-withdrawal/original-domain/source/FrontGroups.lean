import FrontResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WithdrawInput
open CacheOmit
theorem bindReady {x : Except String α} {f : α → Except String β} (a : Ready x)
    (k : ∀ r, x=.ok r → Ready (f r)) : Ready (x >>= f) := by
  obtain ⟨r,h⟩ := a
  simpa only [h,bind,Except.bind] using k r h
private theorem pairedReady {f g : α → Except String β} {tr : β → β}
    (get : (a : α) → Except String {b // f a = .ok b ∧ g a = .ok (tr b)})
    (xs : List α) (good : ∀ a ∈ xs, Ready (get a)) :
    Ready ((omitPriv WithdrawMeaning paired) tr get xs) := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨_,_,_⟩,h⟩ := good a (by simp)
    obtain ⟨⟨_,_,_⟩,t⟩ := ih fun u hu => good u (by simp [hu])
    simp only [omitPriv WithdrawMeaning paired.eq_2,h,t,bind,Except.bind]
    exact ⟨_,rfl⟩
theorem groupsReady {areas : List RuntimeNoteArea}
    (h : ∀ a ∈ areas, Record src ws f n a) : Ready (qualifyGroups src ws f n areas) := by
  induction areas with
  | nil => exact ⟨_,rfl⟩
  | cons a as ih =>
    obtain ⟨t,ht⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨rs,hr,qual⟩ := h a (by simp)
    simp only [qualifyGroups.eq_2,markedOK hr,ht,bind,Except.bind]
    split
    next selected =>
      obtain ⟨row,rfl,kind,name⟩ := if_pos selected ▸ qual
      have active : (omitPriv WithdrawGroups nonCache) row = false := by change (!(row.1 == nixCacheNoteType.toNat && row.2.1 == nixCacheOwner)) = false; rw [kind,name]; rfl
      simp only [active,dif_pos]
      exact ⟨_,rfl⟩
    next other =>
      have ⟨keep,lic⟩ := if_neg other ▸ qual
      have yes : (rs.all (omitPriv WithdrawGroups nonCache) && decide (Licensed src ws [a.area])) = true := by
        exact Bool.and_eq_true_iff.mpr ⟨keep,decide_eq_true lic⟩
      simp only [yes,dif_pos]
      exact ⟨_,rfl⟩
private theorem okBind (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
theorem withdrawReady (g : Geometry src ws n) : Ready (withdrawnGroups src ws n) := by
  obtain ⟨⟨p⟩,hp⟩ := numericOK g.rows g.widths
  have sz := And.intro g.big g.widths
  simp only [withdrawnGroups,markedOK g.haveView,sz,dif_pos,markedOK g.haveTable,g.layout,
    g.kind,hp,markedOK g.sourceWorlds,okBind,and_self]
  split
  apply bindReady
  rotate_left
  · intro ⟨_,_,_⟩ _; exact ⟨_,rfl⟩
  apply pairedReady
  intro w hw
  apply bindReady
  rotate_left
  · intro ⟨_,_,_⟩ _; exact ⟨_,rfl⟩
  apply pairedReady
  intro o ho
  obtain ⟨fit,kind,rows,as,ha,valid⟩ := g.areas w hw o ho
  obtain ⟨⟨z⟩,hz⟩ := numericOK rows g.widths
  obtain ⟨r,hr⟩ := groupsReady valid
  have allowed : need ((Span.mk o g.v.pht.len).within src.size) "elected runtime program table outside file" = .ok () := by simp [need,fit,pure,Except.pure]
  simp only [omitPriv WithdrawMeaning singleOrigin.eq_1,markedOK allowed,kind,dif_pos,hz,markedOK ha,hr,bind,Except.bind]
  exact ⟨_,rfl⟩
end Patchelf.Research.WithdrawInput
