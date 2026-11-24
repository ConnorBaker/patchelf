import Editor.SearchPath

namespace ShrinkFirst

private def present (file : ByteArray) : Bool :=
  [(ByteArray.mk #[47,97]), (ByteArray.mk #[47,100,47,97]), (ByteArray.mk #[47,100,47,98])].contains file

private def first (path name : ByteArray) :=
  (Editor.SearchPath.components path true).find? (fun dir => present (dir.push 47 ++ name))

/-- A total, stable provider oracle elects the leading empty component. Its
    serialized form is consumed before the next directory is appended. -/
theorem lost : let path := (ByteArray.mk #[58,47,100])
    let out := Id.run (Editor.SearchPath.shrink (m := Id) present path
      [(ByteArray.mk #[97]), (ByteArray.mk #[98]), (ByteArray.mk #[97])] [])
    out = (ByteArray.mk #[47,100]) ∧ first path (ByteArray.mk #[97]) = some ByteArray.empty ∧
      first out (ByteArray.mk #[97]) = some (ByteArray.mk #[47,100]) := by decide +kernel

private theorem aux (p : α → Bool) (xs acc : List α) :
    List.filterAuxM (m := Id) p xs acc = (xs.filter p).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.filterAuxM, List.filter, h, ih] <;> rfl

theorem redundant (provides : α → Bool) (xs : List α) :
    (List.filterM (m := Id) (fun x => !provides x) xs).run.length = xs.length ↔
      ∀ a ∈ xs, provides a = false := by
  change (List.filterAuxM (m := Id) (fun x => !provides x) xs []).reverse.length = xs.length ↔ _
  simp only [aux, List.append_nil, List.reverse_reverse]
  simpa only [Bool.not_eq_true'] using
    (List.length_filter_eq_length_iff (p := fun x => !provides x) (l := xs))

end ShrinkFirst
