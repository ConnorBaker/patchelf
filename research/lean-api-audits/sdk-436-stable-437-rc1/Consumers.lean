import Std.Do
import Std.Data.Iterators.Lemmas.Producers.Range
import Init.Data.Iterators.Lemmas.Consumers.Loop

namespace CurrentCaller
-- This is the exact range-list/iterator bridge used by PathIndex.chooseImpl,
-- with its source byte/window predicate abstracted; no alternate search.
theorem first_index (accepts : Nat → Bool) (limit : Nat) :
    (List.range limit).find? accepts = (0...limit).iter.find? accepts := by
  simp only [List.range_eq_toList_rco, ← Std.Rco.toList_iter, Std.Iter.find?_toList]

-- Except adequacy with both exits, applicable to the actual checked slot
-- computation. The caller must prove this Triple from independent resources.
open Std.Do in
 theorem useful_except {x : Except ε α} {P : Prop} {Q : α → Prop}
    (spec : Triple x spred(⌜P⌝) post⟨fun a => ⌜Q a⌝, fun _ => ⌜False⌝⟩)
    (source : P) : ∃ a, x = .ok a ∧ Q a := by
  cases x with
  | ok a => exact ⟨a,rfl,spec source⟩
  | error e => exact False.elim (spec source)

#print axioms first_index
#print axioms useful_except
end CurrentCaller
