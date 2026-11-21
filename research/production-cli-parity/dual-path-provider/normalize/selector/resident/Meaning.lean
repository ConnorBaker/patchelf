import FiniteNeed
open ElfDenotation.FiniteNeed

namespace ResidentPackage

inductive Name | bare | explicit | different
deriving DecidableEq

def env (alias : Bool) : Env Name Nat Unit where
  expand := .ok
  prepare _ n := .ok (if n == .explicit then [22] else [11])
  probe := .hit
  canonical := id
  sonames n := [if n == 22 && !alias then .different else .bare]

def chosen (ns : List Name) (alias := true) :=
  (run (env alias) ⟨ns,none⟩ []).selected

example : chosen [.bare] = [11] := rfl
example : chosen [.explicit,.bare] = [22,22] := rfl
example : chosen [.bare,.explicit] = [11,22] := rfl
example : chosen [.explicit,.bare] false = [22,11] := rfl

end ResidentPackage
