import Lean
import FirstCandidate
import StoredOriginal
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (n,c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    if [`SharedCheck,`StoredPolicy,`RestoreStored,`StoredOriginal,`StoredFile,`GrowingLayout,`SourceLayout,`FirstCandidate,
        `DataRoles,`PublicationProjection,`TrailerTransport,`CleanupSource].contains env.header.moduleNames[i.toNat]! then
      let ax ← collectAxioms n
      if c.isUnsafe || ax.any (fun x => ![`propext,`Classical.choice,`Quot.sound].contains x) then
        throwError "unexpected declaration {n} {ax}"
      count := count+1
      if c matches .thmInfo _ then proofs := proofs+1
  logInfo m!"checked {count} declarations and {proofs} theorems"
