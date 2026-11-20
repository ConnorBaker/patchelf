import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView

theorem ref_traverse (pool : ByteArray) (rows : Array (Nat × Nat)) :
    refStrings pool rows = (rows.filter (stringRefTag ∘ Prod.fst)).mapM (readRef pool) := by
  symm
  rw [Array.mapM_eq_foldlM_push,Array.foldlM_filter (w := rfl)]
  unfold refStrings Array.filterMapM
  congr 1
  funext acc row
  by_cases h : stringRefTag row.1 <;> cases e : readRef pool row <;>
    simp [h,e,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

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
  rcases rows with ⟨rs⟩
  cases h : (rs.filter (stringRefTag ∘ Prod.fst)).mapM (readRef pool) <;>
    simp [ref_traverse,h,Functor.map,Except.map] at success
  subst out
  apply traverse_keys _ _ _ _ h
  intro row val good
  cases found : (StringTable.mk pool).lookup row.2 <;> simp [readRef,found,Pure.pure,Except.pure] at good
  cases good; rfl

theorem refs_append : refStrings pool (xs ++ ys) =
    (do return (← refStrings pool xs) ++ (← refStrings pool ys)) := by
  simp [ref_traverse]

theorem refs_push (seen : refStrings pool rows = .ok prev) (tagged : stringRefTag tag)
    (found : (StringTable.mk pool).lookup i = some text) :
    refStrings pool (rows.push (tag,i)) = .ok (prev.push (tag,text)) := by
  rw [Array.push_eq_append,refs_append,seen]
  simp [ref_traverse,readRef,tagged,found,Bind.bind,Except.bind,Pure.pure,Except.pure]; rfl
end Patchelf.Elf.ClassView
