import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView
namespace PayloadPage
private def Preserves (a b : Except String α) := ∀ v, a=.ok v → b=.ok v
private theorem same (a : Except String α) : Preserves a a := fun _ h => h
private theorem bind (h : Preserves a b) (k : ∀ v, Preserves (f v) (g v)) :
    Preserves (a >>= f) (b >>= g) := by
  intro _ ok
  cases x : a with
  | error e => simp [x,Bind.bind,Except.bind] at ok
  | ok v => exact (by simpa [h v x,Bind.bind,Except.bind] using k v _ (by simpa [x,Bind.bind,Except.bind] using ok))
private theorem loop {f g : α → σ → Except String (ForInStep σ)}
    (h : ∀ a s, Preserves (f a s) (g a s)) (xs : List α) (init : σ) :
    Preserves (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact same _
  | cons a rest ih =>
    simp only [List.forIn_cons]
    apply bind (h a init)
    intro step
    cases step with
    | done v => exact same _
    | yield v => exact ih v

theorem widen (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span)
    (hp : Layout.roundUp src.size p ≤ Layout.roundUp src.size q)
    (h : objectPayload v src ls s p = .ok x) : objectPayload v src ls s q = .ok x := by
  apply (show Preserves (objectPayload v src ls s p) (objectPayload v src ls s q) from ?_) _ h
  unfold objectPayload
  dsimp only
  apply bind (same _)
  intro _
  split
  all_goals try split
  all_goals try exact same _
  all_goals
    simp only [pure_bind]
    apply bind (loop ?_ _ _) (fun _ => same _)
    intro ⟨a,b⟩ data
    dsimp only
    split
    · exact same _
    · try simp only [pure_bind]
      split
      · exact same _
      · exact same _
      · rename_i off _
        apply bind (k := fun _ => same _)
        unfold need Preserves
        by_cases bound : off+(b-a) ≤ Layout.roundUp src.size p
        · simp [bound,Nat.le_trans bound hp]
        · simp [bound,throw]
end PayloadPage
