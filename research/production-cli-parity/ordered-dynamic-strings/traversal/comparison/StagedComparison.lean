import RefTrial
namespace Patchelf.Elf.ClassView.RefTrial

theorem staged_fused (pool : ByteArray) (rows : Array (Nat × Nat)) :
    refStrings pool rows = fused pool rows := by
  rw [refStrings,Array.mapM_eq_foldlM_push,Array.foldlM_filter (w := rfl)]
  unfold fused Array.filterMapM
  congr 1
  funext acc row
  by_cases h : stringRefTag row.1 <;> cases e : readRef pool row <;>
    simp [h,e,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

theorem old_staged (pool : ByteArray) (rows : Array (Nat × Nat)) :
    old pool rows = refStrings pool rows := by
  rw [refStrings,Array.mapM_eq_foldlM_push,Array.foldlM_filter (w := rfl)]
  let next := fun (acc : Array (Nat × ByteArray)) (r : Nat × Nat) =>
    if stringRefTag r.1 then (do return acc.push (← readRef pool r)) else pure acc
  let body := fun r acc => ForInStep.yield <$> next acc r
  have cast : forIn rows #[] body = rows.foldlM next #[] := by simp [body]
  change old pool rows = rows.foldlM next #[]
  rw [← cast]
  simp only [old,bind_pure]
  congr 1
  funext ⟨tag,i⟩ acc
  by_cases h : stringRefTag tag <;> cases e : (StringTable.mk pool).lookup i <;>
    simp_all [body,next,readRef,stringRefTag,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

theorem traverse_keys (f : α → Except ε β) (input : List α) (output : List β)
    (key : ∀ a b, f a = .ok b → k' b = k a) (ok : input.mapM f = .ok output) :
    output.map k' = input.map k := by
  induction input generalizing output with
  | nil => simp [Pure.pure,Except.pure] at ok; subst output; rfl
  | cons a xs ih =>
    cases h : f a <;> cases ys : xs.mapM f <;>
      simp [h,ys,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
    subst output
    simp [key _ _ h,ih _ ys]

theorem ref_tags (success : refStrings pool rows = .ok out) :
    out.toList.map Prod.fst = (rows.toList.filter (stringRefTag ∘ Prod.fst)).map Prod.fst := by
  cases rows with | mk rs =>
    change refStrings pool rs.toArray = .ok out at success
    rw [refStrings,List.filter_toArray,List.mapM_toArray] at success
    cases eq : (rs.filter (stringRefTag ∘ Prod.fst)).mapM (readRef pool) with
    | error e => simp [eq,Functor.map,Except.map] at success
    | ok xs =>
      simp [eq,Functor.map,Except.map] at success
      subst out
      apply traverse_keys _ _ _ _ eq
      intro a b h
      cases v : (StringTable.mk pool).lookup a.2 <;> simp [readRef,v,Pure.pure,Except.pure] at h
      subst b
      rfl

end Patchelf.Elf.ClassView.RefTrial
