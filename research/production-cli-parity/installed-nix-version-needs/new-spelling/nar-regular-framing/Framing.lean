import Std
namespace NarFraming

theorem prefix_before_separator {α : Type} (d : α) (left right query : List α)
    (absent : d ∉ query) (h : query <+: left ++ d :: right) : query <+: left := by
  induction left generalizing query with
  | nil =>
    rcases List.prefix_cons_iff.mp h with empty | ⟨tail,rfl,_⟩
    · simp [empty]
    · exact False.elim (absent (by simp))
  | cons a left ih =>
    cases query with
    | nil => simp
    | cons b query =>
      obtain ⟨rfl,tailPrefix⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨rfl,ih query (fun hm => absent (by simp [hm])) tailPrefix⟩

theorem infix_separator {α : Type} (d : α) (left right query : List α)
    (absent : d ∉ query) :
    query <:+: left ++ d :: right ↔ query <:+: left ∨ query <:+: right := by
  constructor
  · intro h
    induction left with
    | nil =>
      rcases List.infix_cons_iff.mp h with pref | rest
      · have empty := List.prefix_nil.mp (prefix_before_separator d [] right query absent pref)
        simp [empty]
      · exact Or.inr rest
    | cons a left ih =>
      rcases List.infix_cons_iff.mp h with pref | rest
      · exact Or.inl (prefix_before_separator d (a::left) right query absent pref).isInfix
      · rcases ih rest with front | back
        · exact Or.inl (List.infix_cons front)
        · exact Or.inr back
  · rintro (front | back)
    · exact List.infix_append_of_infix_left front
    · exact List.infix_append_of_infix_right (List.infix_cons back)
theorem framed_iff {α : Type} (d e : α) (left body right query : List α)
    (hd : d ∉ query) (he : e ∉ query)
    (hl : ¬ query <:+: left) (hr : ¬ query <:+: right) :
    query <:+: left ++ d :: (body ++ e :: right) ↔ query <:+: body := by
  rw [infix_separator d left (body ++ e :: right) query hd,
      infix_separator e body right query he]
  simp [hl,hr]
#print axioms infix_separator
#print axioms framed_iff
end NarFraming
