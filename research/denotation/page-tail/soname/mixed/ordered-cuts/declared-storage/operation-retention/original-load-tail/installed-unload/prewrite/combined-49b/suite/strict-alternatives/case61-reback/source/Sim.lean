import Patchelf.Elf.RebackPath
namespace Reback
def Sim (r : α → β → Prop) (a : Except String α) (b : Except String β) :=
  ∀ x, a = .ok x → ∃ y, b = .ok y ∧ r x y

theorem simBind (a : Except String α) (b : Except String β)
    (f : α → Except String γ) (g : β → Except String δ)
    (ab : Sim r a b) (k : ∀ x y, r x y → Sim s (f x) (g y)) :
    Sim s (a >>= f) (b >>= g) := by
  intro c hc
  cases ha : a with
  | error err => simp [ha,bind,Except.bind] at hc
  | ok x =>
    obtain ⟨y,hy,hxy⟩ := ab x ha
    simpa [hy,bind,Except.bind] using k x y hxy c (by simpa [ha,bind,Except.bind] using hc)
theorem simPure (r : α → β → Prop) (a b) (h : r a b) : Sim r (pure a) (pure b) := by
  intro _ eq; cases eq; exact ⟨_,rfl,h⟩
def step (r : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .yield x,.yield y | .done x,.done y => r x y
  | _,_ => False
theorem simForList (xs : List ι) (a : α) (b : β) (ab : r a b)
    (f : ι → α → Except String (ForInStep α)) (g : ι → β → Except String (ForInStep β))
    (each : ∀ i x y, r x y → Sim (step r) (f i x) (g i y)) :
    Sim r (forIn xs a f) (forIn xs b g) := by
  induction xs generalizing a b with
  | nil => exact simPure r _ _ ab
  | cons i rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply simBind _ _ _ _ (each i a b ab)
    intro st su h
    cases st <;> cases su <;> simp only [step] at h <;> first | exact simPure r _ _ h | exact ih _ _ h | contradiction

theorem simForArray (xs : Array ι) (a : α) (b : β) (ab : r a b)
    (f : ι → α → Except String (ForInStep α)) (g : ι → β → Except String (ForInStep β))
    (each : ∀ i x y, r x y → Sim (step r) (f i x) (g i y)) :
    Sim r (forIn xs a f) (forIn xs b g) := by
  simpa using simForList xs.toList a b ab f g each
end Reback
