import Lean
import Main

open Lean
run_elab do
  let env ← getEnv
  let mut seen := 0
  let roots := [`Editor.Header.onKind, `Editor.Header.checkKind, `Editor.Header.onKind_set,
    `Editor.Header.check, `Editor.Header.check_set, `Editor.Header.checkKind_set,
    `Editor.Header.kind_word, `Editor.Header.previousCheck, `Editor.Header.exact_check,
    `Editor.Header.discard_kind, `previousChange, `previousMain, `withHeader, `tail,
    `old_shape, `new_shape, `admitted, `sameChange, `all_commands, `CommandLaw, `fourDigits]
  for (n,d) in env.constants.toList do
    unless roots.any (·.isPrefixOf (privateToUserName n)) do continue
    let ax ← collectAxioms n
    if d.isUnsafe || ax.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
      throwError "unexpected declaration {n}: {ax}"
    seen := seen+1
  if seen == 0 then throwError "no proof declarations"
  logInfo m!"{seen} declarations"
#print axioms Editor.Header.exact_check
#print axioms Editor.Header.kind_word
#print axioms Editor.Header.checkKind_set
#print axioms sameChange
#print axioms all_commands
#print axioms CommandLaw.main_after_read
