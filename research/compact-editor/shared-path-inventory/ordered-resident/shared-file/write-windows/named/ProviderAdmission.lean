import BeforeProvider
open Editor Header Dynamic FileReading Wheel
open private removal from Provider
abbrev Includes (a b : Option α) := ∀ x, a = some x → b = some x
private theorem same (a : Option α) : Includes a a := fun _ h => h
private theorem next {a b : Option α} {f g : α → Option β} (arg : Includes a b)
    (result : ∀ x, Includes (f x) (g x)) : Includes (a >>= f) (b >>= g) := by
  intro y h
  obtain ⟨x,ax,fy⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x,arg x ax,result x y fy⟩
attribute [local irreducible] verified Wheel.acquire Fit.Named.project LegacyNamed.project Wheel.predicted
  Fit.referencesAt PathRemoval.retained PathRemoval.archivedRetained OrderedNames.namedAfter OrderedNames.archivedAfter
set_option maxHeartbeats 200000
set_option maxRecDepth 50000
theorem removeDomain (src : ByteArray) : Includes (PathRemoval.archivedRetained src) (PathRemoval.retained src) := by
  unfold PathRemoval.archivedRetained PathRemoval.retained
  repeat' first
    | with_reducible exact same _
    | (with_reducible apply next; first | with_reducible exact same _ | exact fun _ => Fit.Named.transported)
      intro x
      cases x
      try dsimp only
namespace WheelProvider
theorem tailDomain {mid name ns} (before : pathNames? mid = .ok (some ns)) (hn : OrderedNames.Named mid name)
    (cache : cacheMarker mid = false) :
    Includes (archivedRemoval mid name ns before hn cache) (removal mid name ns before hn cache) := by
  unfold archivedRemoval removal
  split
  · with_reducible exact same _
  · repeat' first
      | with_reducible exact same _
      | (with_reducible apply next; first | with_reducible exact same _ | apply removeDomain | exact fun _ => OrderedNames.after_includes _ _)
        intro x
        cases x
        try dsimp only
theorem providerDomain (src : ByteArray) (name : String) : Includes (archivedProvider src name) (construct src name) := by
  unfold archivedProvider construct
  apply next (fun _ => OrderedNames.file_includes _ _)
  rintro ⟨⟨ws,_⟩,h⟩
  dsimp only
  repeat' first
    | with_reducible exact same _
    | (with_reducible apply next; first | with_reducible exact same _ | apply tailDomain)
      intro x
      cases x
      try dsimp only
  rename_i ns _
  cases ns <;> dsimp only
  all_goals repeat' first
    | with_reducible exact same _
    | (with_reducible apply next; first | with_reducible exact same _ | apply tailDomain)
      intro x
      cases x
      try dsimp only
end WheelProvider
