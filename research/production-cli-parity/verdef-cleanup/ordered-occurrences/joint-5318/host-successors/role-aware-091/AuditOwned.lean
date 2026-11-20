import CertifiedWitness
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let name := env.header.moduleNames[idx.toNat]!
    if ["RelocationSpan", "RuntimeStage", "SoleDynamic", "ZeroGeometry", "TypedPayload", "RawPool", "Intervals", "RelocationFactoring", "Ordered", "SourceEntries", "PerRunOutput", "Owners", "TypedTables", "OriginalFields", "RetainedSegmentCheck", "Output", "RetainedAtResult", "ProgramPlan", "ActualRelocations", "DynamicInput", "RowPayload", "TypedPublication", "LiteralDash", "DecodedFrame", "TypedSuccess", "StagedQualification", "TypedDynamicStage", "Spare", "Compact", "StagedTables", "RelocationPath", "RelocationGeometry", "SourceStage", "RelocationJoin", "TypedDynamic", "NativeWord", "FinalClass", "TypedWitness", "CertifiedWitness", "RelocationTables", "Assembly", "NativeWord64", "RetainedSegments", "InsertionOutput", "TypedPlacement", "RelocationRequests", "StagedView", "JointOrdinarySource", "DynamicWitness", "Reparse", "NativePublic", "OrdinaryInput", "StagedBindings", "OwnersWitness", "PoolRead", "MaterialAdmission", "FiniteValidation", "Singleton", "Insertion", "Operational", "SectionBounds", "StageAcceptance", "DynamicRows", "TableAdmission", "Publication", "RelocationResources", "LiteralOutput", "Room", "Bound"].contains name.toString then
      logInfo m!"OWN {name} {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
