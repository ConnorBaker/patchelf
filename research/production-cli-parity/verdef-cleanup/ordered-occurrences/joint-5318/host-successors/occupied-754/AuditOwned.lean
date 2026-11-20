import CertifiedWitness
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let name := env.header.moduleNames[idx.toNat]!
    if ["ActualRelocations", "Assembly", "Bound", "CertifiedWitness", "Compact", "DecodedFrame", "DynamicInput", "DynamicRows", "DynamicWitness", "FinalClass", "FiniteValidation", "Insertion", "InsertionOutput", "Intervals", "JointOrdinarySource", "LiteralDash", "LiteralOutput", "MaterialAdmission", "NativePublic", "NativeWord", "NativeWord64", "Operational", "Ordered", "OrdinaryInput", "OriginalFields", "Output", "Owners", "OwnersWitness", "PerRunOutput", "PoolRead", "ProgramPlan", "Publication", "RawPool", "RelocationFactoring", "RelocationGeometry", "RelocationJoin", "RelocationPath", "RelocationRequests", "RelocationResources", "RelocationSample", "RelocationSpan", "RelocationTables", "Reparse", "RetainedAtResult", "RetainedSegmentCheck", "RetainedSegments", "Room", "RowPayload", "RuntimeActive", "RuntimeStage", "RuntimeWhole", "SectionBounds", "Singleton", "SoleDynamic", "SourceEntries", "SourceStage", "Spare", "StageAcceptance", "StagedBindings", "StagedQualification", "StagedTables", "StagedView", "TableAdmission", "TypedDynamic", "TypedDynamicStage", "TypedPayload", "TypedPlacement", "TypedPublication", "TypedSuccess", "TypedTables", "TypedWitness", "ZeroGeometry"].contains name.toString then
      logInfo m!"OWN {name} {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
