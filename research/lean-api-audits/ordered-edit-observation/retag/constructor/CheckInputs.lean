import FromFile
import Inclusion
import Lean

open Lean Meta Elab Command

/- Check each dependent binder in the released theorem against the migration proof in the same context. -/
run_cmd liftTermElabM do
  let old ← getConstInfo ``OrderedRetag.fromOriginal
  let migrated ← getConstInfo ``ConstructRetag.oldIncluded
  forallTelescope old.type fun xs _ => do
    let mut target := migrated.type
    for x in xs do
      let .forallE _ dom body _ := target | throwError "missing historical binder"
      unless ← isDefEq dom (← inferType x) do throwError "different historical binder at {x}"
      target := body.instantiate1 x
    if target.isForall then throwError "extra migration assumption"
    logInfo m!"all {xs.size} historical input binders agree definitionally"
