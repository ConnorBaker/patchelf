import FittingInclusion
import Lean.Util.CollectAxioms
open Lean Meta in
run_meta do
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  for decl in [``Wheel.View.schedule_eq,``Wheel.View.run_source,``Comparison.sourceInclusion,
      ``Comparison.boundedWindow,``Comparison.retainedFromSites,``Comparison.namedInclusion,``Comparison.removeFile,
      ``Comparison.fittingPositive,``Comparison.nixFile] do
    let used ← collectAxioms decl
    unless used.all allowed.contains do throwError "additional trust in {decl}: {used}"
    logInfo m!"{decl}: {used}"
