import Audit
import Lean.Util.FoldConsts
open Lean

private def projectModule (env : Environment) (n : Name) :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString

private partial def used (env : Environment) (owned : List String)
    (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  if !(projectModule env n).any owned.contains then return seen
  let mut seen := seen.insert n
  let some c := env.checked.get.find? n | return seen
  let mut dependencies := c.type.getUsedConstants
  match c with
  | .defnInfo c => dependencies := dependencies ++ c.value.getUsedConstants
  | .thmInfo c => dependencies := dependencies ++ c.value.getUsedConstants
  | .opaqueInfo c => dependencies := dependencies ++ c.value.getUsedConstants
  | .inductInfo c => dependencies := dependencies ++ c.ctors.toArray
  | _ => pure ()
  for d in dependencies do seen := used env owned d seen
  return seen

run_meta do
  let roots := [
    ``CommandLaw.build_same,
    ``CommandLaw.build_deferred,
    ``CommandLaw.noDefaultLib_existing,
    ``CommandLaw.printBefore,
    ``selected_word,
    ``FirstProvider.first_shrink,
    ``Editor.Dynamic.insertPath_reads,
    ``TerminalRow.insert,
    ``TerminalRow.atStop,
    ``CommandLaw.noSort,
    ``CommandLaw.clear_fixed,
    ``Editor.Dynamic.insertName_reads,
    ``TerminalRow.write_away,
    ``CommandLaw.build_mode,
    ``CommandLaw.build_deferred_mode,
    ``CommandLaw.noDefaultLib_mode,
    ``CommandLaw.clear_fixed_mode,
    ``CommandLaw.build_no_search,
    ``OSAbi.changed,``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined,
      ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``firstPathCommand, ``firstEmptyFile, ``appendPathCommand, ``NixFixup.construct, ``NixFixup.fromOriginal, ``Fit.qualify, ``Resident.sourceFile, ``Wheel.construct]
  let owned := ["AbiFile", "Audit", "ClearFile", "ClearedWord", "Compound", "FileReading", "FileRealization", "FirstPath", "FittingNames", "FlagFile", "ForceStage", "ForcedGeometry", "Frame", "Local", "Named", "NeededGeometry", "NixFixup", "NixPackage", "NoSort", "OneInput", "PathConstruction", "ProjectedPath", "Public", "Published", "Recorded", "Resident", "Roster", "Slot", "Snapshot", "SourceFile", "VersionFields", "Warning", "WheelDirectory", "WheelFile", "WheelOperands", "WheelStage", "Winner"]
  let env ← getEnv
  let marked := roots.foldl (fun s n => used env owned n s) {}
  let reviewed := ["Fit.assignSame", "_private.Resident.0.Resident.chosen", "_private.Resident.0.Resident.fixedFold", "Resident.assignResident",
    "Resident.firstStored_of_read", "Resident.firstStored", "Fit.roster", "Fit.fittingRoster", "Fit.Covered",
    "_private.Roster.0.Fit.rewritten", "_private.Roster.0.Fit.graph", "CommandLaw.pureIO",
    "Recorded.target", "Recorded.selectedM"]
  for wanted in reviewed do
    let some (name, _) := env.constants.toList.find? (fun (name,_) => toString name == wanted)
      | throwError "missing audited constant {wanted}"
    IO.println s!"{projectModule env name} {marked.contains name} {name}"
