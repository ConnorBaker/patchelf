import Lean
open Lean Meta Elab Tactic
/-- Independently elaborated declarations can reuse differently named matchers.
    Expand only their compiler-registered case functions. -/
elab "expand_matchers" : tactic => do
  let env ← getEnv
  liftMetaTactic1 fun g => g.deltaTarget fun n => isMatcherCore env n || isSparseCasesOn env n
