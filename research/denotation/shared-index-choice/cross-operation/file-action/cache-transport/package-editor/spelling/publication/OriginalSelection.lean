import OrderedOffers

open Patchelf Elf ClassView StoredNeeded
namespace PrivateSpellingPublication

private def Related (r : α → β → Prop) (p : Q α) (q : Q β) :=
  ∀ {src a b xs ys}, p.run src = .ok (a,xs) → q.run src = .ok (b,ys) → r a b

private theorem bindRelated {p : Q γ} {l : γ → Q α} {k : γ → Q β}
    (next : ∀ c, Related r (l c) (k c)) : Related r (p >>= l) (p >>= k) := by
  intro src a b xs ys left right
  cases h : p.run src with
  | error e => simp [Bind.bind,thenQ,h,Except.bind] at left
  | ok pair =>
    obtain ⟨c,reads⟩ := pair
    cases hl : (l c).run src <;> simp [Bind.bind,thenQ,h,hl,Except.bind,pure,Except.pure] at left
    cases hr : (k c).run src <;> simp [Bind.bind,thenQ,h,hr,Except.bind,pure,Except.pure] at right
    obtain ⟨rfl,rfl⟩ := left
    obtain ⟨rfl,rfl⟩ := right
    exact next c hl hr

private theorem pureRelated (h : r a b) : Related r (pure a) (pure b) := by
  intro src x y xs ys left right
  cases left; cases right; exact h

/-- Projecting the originating string pools yields the same ordered sites from this ELF. -/
theorem selectedSites (size : Nat) :
    Related (fun a b => a.1.1 = b.1.1 ∧ a.1.2.map Prod.fst = b.1.2 ∧ a.2 = b.2)
      (selectWith (fun s rt sh => (s,rt,sh)) size) (select size) := by
  unfold select selectWith
  apply bindRelated
  intro p
  unfold Selection.load
  apply bindRelated
  intro linked
  apply bindRelated
  intro runtime
  cases h : p.version with
  | none =>
    apply bindRelated
    intro unused
    apply pureRelated
    simp [Selection.sites,h,List.map_map,Function.comp_def]
  | some v =>
    obtain ⟨body,pool,fields⟩ := v
    apply bindRelated
    intro vs
    apply pureRelated
    simp [Selection.sites,h,List.map_map,Function.comp_def]

end PrivateSpellingPublication
