import Lean
import CheckedGroup
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let own := [`Placement,`Payload,`CheckedGroup,`Projection,`Installed].contains env.header.moduleNames[i]! ||
      ([`originalLoads,`headerFrames,`roundUp,`allocationOccupancy,`offsetBits,`shiftPhdr,`placedPayload,
        `finishAt,`OriginalLayout,`originalLayout,`placeGroup,`freshPlace,`frozenPlace,`frozen_place].any fun decl =>
          (`Editor.Dynamic ++ decl).isPrefixOf name)
    if !own then continue
    if decl.isUnsafe || (← collectAxioms name).any (fun a => ![`propext,`Quot.sound,`Classical.choice].contains a) then
      throwError "unexpected declaration {name}"
    count := count + 1
  if count < 85 then throwError "incomplete audit"
  logInfo m!"{count} declarations verified"
