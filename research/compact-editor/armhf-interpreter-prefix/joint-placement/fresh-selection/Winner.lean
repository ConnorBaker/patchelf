import Editor.Interpreter
namespace Editor.Interpreter
private def Has (x : E α) := ∃ a, x = .ok a
private theorem unitHas (x : α) : Has (pure x) := ⟨x,rfl⟩
private theorem bindHas {x : E α} {f : α → E β} (h : Has x) (k : ∀ a, Has (f a)) : Has (x >>= f) := by
  obtain ⟨a,ha⟩ := h; simpa [ha,bind,Except.bind] using k a
private theorem loopHas (xs : List α) (b : β) (f : α → β → E (ForInStep β))
    (h : ∀ a v, Has (f a v)) : Has (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact ⟨_,rfl⟩
  | cons a as ih =>
    rw [List.forIn_cons]
    apply bindHas (h a b); intro v; cases v with
    | done a => exact unitHas a
    | yield a => exact ih a
private theorem arrayHas (xs : Array α) (b : β) (f : α → β → E (ForInStep β))
    (h : ∀ a v, Has (f a v)) : Has (forIn xs b f) := by
  rw [←Array.forIn_toList]; exact loopHas _ _ _ h

theorem choose_has (src path : ByteArray) (s : Site) (ps : Table) (p : Header.Entry) (r : Room)
    (other : Unit → E {b // Reads b path}) (ok : ∃ v, other () = .ok v) :
    ∃ b, choose src path s ps p r other = .ok b := by
  change Has _
  unfold choose
  dsimp only
  simp only [pure_bind]
  repeat' first
    | exact ok
    | with_reducible apply unitHas
    | with_reducible apply loopHas; intro a v
    | with_reducible apply arrayHas; intro a v
    | with_reducible apply bindHas
    | intro a
    | split
