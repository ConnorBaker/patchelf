import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView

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


theorem refs_append : refStrings pool (xs ++ ys) =
    (do return (← refStrings pool xs) ++ (← refStrings pool ys)) := by
  simp [refStrings]

theorem refs_push (seen : refStrings pool rows = .ok prev) (tagged : stringRefTag tag)
    (found : (StringTable.mk pool).lookup i = some text) :
    refStrings pool (rows.push (tag,i)) = .ok (prev.push (tag,text)) := by
  rw [Array.push_eq_append,refs_append,seen]
  simp [refStrings,readRef,tagged,found,Bind.bind,Except.bind,Pure.pure,Except.pure]; rfl
end Patchelf.Elf.ClassView
