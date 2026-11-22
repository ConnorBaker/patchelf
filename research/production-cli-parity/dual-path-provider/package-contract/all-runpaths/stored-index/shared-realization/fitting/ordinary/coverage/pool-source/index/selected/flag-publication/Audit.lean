import Lean
import CheckPublished
import AnyPreferred
open Lean
run_elab do
  let env ← getEnv
  let mut total := 0
  let mut proofs := 0
  let owners := ["OSPathFrame","PublicationProjection","OrdinaryPublication","OrderedPayload","MovingPayload","MovedPublish","DispatchMove","CapacityMiss","ClassMiss","PublishedMove","CheckPublished","AnyPreferred","SourceRepair","CertifiedChoice"]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if owners.contains env.header.moduleNames[idx.toNat]!.toString then
      let ax ← collectAxioms name
      if info.isUnsafe || ax.any (fun n => ![`propext,`Classical.choice,`Quot.sound].contains n) then
        throwError "unexpected declaration {name} {ax}"
      total := total+1
      if info matches .thmInfo _ then proofs := proofs+1
  logInfo m!"owned {total}, theorems {proofs}, standard axioms"
