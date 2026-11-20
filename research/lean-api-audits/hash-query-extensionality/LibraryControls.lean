import QuerySupport
import Std.Data.HashMap.Lemmas
import Mathlib.Data.Set.Function

open ElfDenotation ElfDenotation.SymbolHash
example (left right : Std.HashMap Name (Check (List Nat)))
    (h : ∀ q : Name, left[q]? = right[q]?) : left.Equiv right :=
  .of_forall_getElem?_eq h

example (xs ys : List Name) (l r : Name → Check (List Nat))
    (lm : ∀ q ∉ xs, l q = .ok []) (rm : ∀ q ∉ ys, r q = .ok []) :
    agreeOnNames xs ys l r ↔ Set.EqOn l r Set.univ := by
  rw [Set.eqOn_univ, agreeOnNames_iff _ _ _ _ lm rm, funext_iff]
