import Lean
import Main
open Lean
run_elab do
  let env ← getEnv
  let mut n := 0
  for (name, decl) in env.constants.toList do
    unless (`CommandLaw).isPrefixOf (privateToUserName name) do continue
    let axioms ← collectAxioms name
    if decl.isUnsafe || axioms.any (fun a => ![`propext,`Quot.sound,`Classical.choice].contains a) then
      throwError "unexpected declaration {name} {axioms}"
    n := n+1
  if n == 0 then throwError "no command proof declarations"
  logInfo m!"{n} command declarations"
#print axioms CommandLaw.change_eq
#print axioms CommandLaw.main_after_read
