import CrossLinkedLists
open Patchelf.Elf ClassView StoredNeeded NameWalk
namespace CacheRoles

theorem map_of_map_eq {α β γ : Type} (g : α → β) (f : α → γ)
    (respects : ∀ a b, g a = g b → f a = f b)
    {xs ys : List α} (same : xs.map g = ys.map g) : xs.map f = ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp_all
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same ⊢
      exact ⟨respects x y same.1,ih same.2⟩

theorem role_fields {a b : PathNameRole} (same : roleMeaning a = roleMeaning b) :
    a.rows=b.rows ∧ a.symbols=b.symbols ∧ a.strings=b.strings ∧ a.uses=b.uses := by
  simpa only [roleMeaning,Prod.mk.injEq] using same

theorem semantics {v u : View} {symbols : DeclaredSymbolNames} {linked : Array PathNameRole}
    {before after : Worlds} (same : before.map worldMeaning = after.map worldMeaning) :
    (⟨v,symbols,linked,before⟩ : PathNameSource).meaning = (⟨u,symbols,linked,after⟩ : PathNameSource).meaning ∧
    MappedPathSet.policies ⟨v,symbols,linked,before⟩ = MappedPathSet.policies ⟨u,symbols,linked,after⟩ := by
  have worlds {α : Type} (f : PathNameRole → α) (respects : ∀ a b, roleMeaning a=roleMeaning b → f a=f b) :
      before.map (fun (p,rs) => (p,rs.map f)) = after.map (fun (p,rs) => (p,rs.map f)) := by
    apply map_of_map_eq worldMeaning _ _ same
    intro a b h
    have h' : a.1=b.1 ∧ a.2.map roleMeaning=b.2.map roleMeaning := by
      simpa only [worldMeaning,Prod.mk.injEq] using h
    exact Prod.ext h'.1 (map_of_map_eq roleMeaning f respects h'.2)
  constructor
  · unfold PathNameSource.meaning
    congr 1
    · exact congrArg (Prod.mk symbols) (worlds (·.symbols) fun _ _ h => (role_fields h).2.1)
    · exact worlds (·.strings) fun _ _ h => (role_fields h).2.2.1
  · unfold MappedPathSet.policies
    dsimp only
    congr 1
    apply worlds
    intro a b h
    obtain ⟨rows,_,strings,_⟩ := role_fields h
    simp only [rows,strings]
end CacheRoles
#print axioms CacheRoles.semantics
