import Editor.SearchPath.FirstProvider
import Batteries.Tactic.OpenPrivate
open FirstProvider
open private spelling bytes from Editor.SearchPath.FirstProvider
open Editor.SearchPath
namespace Compare
def shrinkDirs [Monad m] (probe : ByteArray → m Bool) (dirs : List ByteArray)
    (needed prefixes : List ByteArray) (trace : Option (ByteArray → m Unit) := none) : m ByteArray := do
  let mut pending := needed
  let mut result := #[]
  let unrestricted := prefixes.isEmpty
  for dir in dirs do
    let relative := (unrestricted || !dir.isEmpty) && dir[0]? != some 47
    if !relative then
      unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do
        if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH because of non-allowed prefix".toUTF8)
        continue
      let base := dir.push 47
      let rest ← pending.filterM fun name => return !(← probe (base ++ name))
      if rest.length == pending.length then
        if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH".toUTF8)
        continue
      pending := rest
    result := result.push dir
  if !unrestricted then return result.foldl append ByteArray.empty
  if result.size == 1 && result[0]! == ByteArray.empty then return ":".toUTF8
  return (result.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty

private def raw (ds : Array ByteArray) :=
  (ds.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty

private theorem render_eq (ds : Array ByteArray) :
    render ds = (if ds.size == 1 && ds[0]! == ByteArray.empty then ":".toUTF8 else raw ds) := by
  rcases ds with ⟨ds⟩
  cases ds with
  | nil => rfl
  | cons d ds =>
    have e := spelling (d::ds)
    by_cases h : (raw ⟨d::ds⟩).isEmpty = true
    · have eq : raw ⟨d::ds⟩ = .empty := by simpa [ByteArray.isEmpty] using h
      change bytes (raw ⟨d::ds⟩) = _ at e
      rw [eq] at e
      cases ds with
      | nil =>
        have empty : d = .empty := by
          cases d with | mk a => cases a with | mk xs => cases xs <;> simp [List.intercalate,bytes] at e ⊢ <;> rfl
        subst d; rfl
      | cons _ _ => simp [List.intercalate_cons_of_ne_nil,bytes] at e
    · change (if (raw ⟨d::ds⟩).isEmpty && _ then _ else _) = _
      rw [show (raw ⟨d::ds⟩).isEmpty = false by simpa using h]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      split
      · rename_i singleton
        have len : ds.length = 0 := by simpa using (Bool.and_eq_true_iff.mp singleton).1
        obtain rfl := List.length_eq_zero_iff.mp len
        have e := (Bool.and_eq_true_iff.mp singleton).2
        change (d.data == ByteArray.empty.data) = true at e
        obtain rfl := ByteArray.ext (beq_iff_eq.mp e)
        exact (h rfl).elim
      · rfl

private theorem fold_for_bind [Monad m] [LawfulMonad m] (xs : List α) (init : β)
    (f : β → α → m β) (g : α → β → m (ForInStep β)) (out out' : β → m γ)
    (same : ∀ a b, g a b = ForInStep.yield <$> f b a) (output : ∀ b, out b = out' b) :
    (xs.foldlM f init >>= out) = (forIn xs init g >>= out') := by
  have run : xs.foldlM f init = forIn xs init g := by
    induction xs generalizing init with
    | nil => rfl
    | cons a xs ih => simp [List.forIn_cons,same,←ih]
  rw [run]; exact bind_congr output

set_option pp.funBinderTypes false in
theorem schedule [Monad m] [LawfulMonad m] (p : ByteArray → m Bool) (dirs ns prefixes : List ByteArray)
    (trace : Option (ByteArray → m Unit)) :
    Editor.SearchPath.shrinkDirs p dirs ns prefixes trace = Compare.shrinkDirs p dirs ns prefixes trace := by
  unfold Editor.SearchPath.shrinkDirs Compare.shrinkDirs
  dsimp only
  apply fold_for_bind
  · intro d s
    unfold visit
    generalize ((prefixes.isEmpty || !d.isEmpty) && d[0]? != some 47) = relative
    generalize (prefixes.isEmpty || prefixes.any (fun p => d.extract 0 p.size == p)) = allowed
    cases relative <;> cases allowed <;> cases trace <;>
      simp [map_bind,Functor.map_map]
    all_goals apply bind_congr; intro rest; split <;> simp
  · intro s
    cases s with | mk _ ds =>
      cases h : prefixes.isEmpty <;> simp [render_eq,raw]
      split <;> rfl
end Compare
