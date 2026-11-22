import Std.Do.Triple.SpecLemmas
open Std Do
namespace RangeWP

theorem through {α ε : Type} (n count : Nat) (room : n < count)
    (states : Nat → α) (out : Except ε α) (step : Nat → α → Except ε (ForInStep α))
    (next : ∀ i < n, step i (states i) = .ok (.yield (states (i+1))))
    (last : step n (states n) = out.map ForInStep.done) :
    forIn [:count] (states 0) step = out := by
  let inv : Invariant [:count].toList α (.except ε .pure) := post⟨
    fun (c,b) => ⌜if c.pos = count then .ok b = out else c.pos ≤ n ∧ b = states c.pos⌝,
    fun e => ⌜.error e = out⌝⟩
  have loop := Spec.forIn_range (init := states 0) (f := step) inv (by
    intro pref cur suff h b
    have ord : cur = pref.length := by simpa using List.eq_of_range'_eq_append_cons h
    have bound : pref.length < count := by have dim := congrArg List.length h; simp [Std.Legacy.Range.toList] at dim; omega
    subst cur
    change (if pref.length = count then .ok b = out else pref.length ≤ n ∧ b = states pref.length) → _
    rw [if_neg (by omega)]
    rintro ⟨le,rfl⟩
    by_cases atEnd : pref.length = n
    · rw [show step pref.length (states pref.length) = out.map ForInStep.done from atEnd ▸ last]
      cases out with
      | error e => exact rfl
      | ok a =>
        change (if [:count].toList.length = count then .ok a = (Except.ok a : Except ε α) else _)
        simp [Std.Legacy.Range.toList]
    · rw [next _ (by omega)]
      change (if (pref ++ [pref.length]).length = count then _ else _)
      simp [show pref.length+1≠count by omega,show pref.length+1≤n by omega])
  apply Except.of_wp_eq rfl (· = out)
  simpa [inv,Triple.iff,Std.Legacy.Range.toList,show 0 ≠ count by omega] using loop
end RangeWP
