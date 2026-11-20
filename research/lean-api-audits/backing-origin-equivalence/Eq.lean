import Backing754
namespace Patchelf.Elf.ClassView

private def liftStep (f : α → β) : ForInStep α → ForInStep β
  | .done x => .done (f x)
  | .yield x => .yield (f x)

private theorem loopMap (xs : List Nat) (f : Nat → α → Except String (ForInStep α))
    (g : Nat → β → Except String (ForInStep β)) (pack : β → α)
    (step : ∀ i b, f i (pack b) = (g i b).map (liftStep pack)) (b : β) :
    forIn xs (pack b) f = (forIn xs b g : Except String β).map pack := by
  induction xs generalizing b with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, List.forIn_cons, step]
    cases h : g i b with
    | error => rfl
    | ok s =>
      cases s with
      | done => rfl
      | yield next => exact ih next

theorem backingWith_equivalent (v : View) (fs : Nat) (p : Nat → Slot → Nat) (va n : Nat) :
    v.backingWith754 fs p va n = v.backingWith fs p va n := by
  unfold View.backingWith754 View.backingWith View.backingOriginWith
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  let pack := fun (a : Array Nat) => a.map fun origin => (⟨origin,n⟩ : Span)
  have finish (xs : List Nat) (f : Nat → Array Span → Except String (ForInStep (Array Span)))
      (g : Nat → Array Nat → Except String (ForInStep (Array Nat)))
      (s : Array Span → Except String Span) (t : Array Nat → Except String Nat)
      (step : ∀ i b, f i (pack b) = (g i b).map (liftStep pack))
      (last : ∀ b, s (pack b) = (t b).map (fun pos => (⟨pos,n⟩ : Span))) :
      (forIn xs #[] f >>= s) =
        (forIn xs #[] g >>= t : Except String Nat).map (fun pos => (⟨pos,n⟩ : Span)) := by
    have eq := loopMap xs f g pack step #[]
    simp only [pack, Array.map_empty] at eq
    rw [eq]
    cases h : (forIn xs #[] g : Except String (Array Nat)) with
    | error => rfl
    | ok b => exact last b
  apply finish
  · intro i b
    simp only [pure_bind, need]
    repeat' split
    all_goals simp_all [liftStep, pack, Except.map, pure, Except.pure, bind, Except.bind]
  · intro arr
    dsimp only [pack]
    by_cases h : arr.size = 1
    · obtain ⟨val,rfl⟩ := Array.size_eq_one_iff.mp h
      rw [Array.map_singleton]
      rfl
    · delta View.backingWith754.match_1 uniqueIndex.match_3
      simp only [Array.size_map, h, ↓reduceDIte]
      rfl
end Patchelf.Elf.ClassView
