import Lean
import StoredSonameIdentity
import VerifySoname

open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`Patchelf.Elf.ClassViewFrame, `Patchelf.Elf.ClassDynamicReadback, `NoteMemoryView, `MappedElection, `StoredSonamePlan, `SonameProjection, `SonameRows, `StoredSonameEffect, `Relocations, `SonameRelocations, `LinkedVerdef, `RuntimeVerdef, `StoredSonameSource, `StoredSonameIdentity, `ForeignOutput, `ForeignArgs, `NeededDash, `ForeignIngress, `SonameDash, `SonamePublication, `StoredSonameCommand, `VerifySoname]
  let ids ← mods.mapM fun m => do
    let some i := env.getModuleIdx? m | throwError "missing {m}"
    return i
  let mut total := 0
  for (decl, _) in env.constants.toList do
    if (env.getModuleIdxFor? decl).any ids.contains then
      let ax ← collectAxioms decl
      unless ax.all ([``propext, ``Quot.sound, ``Classical.choice].contains ·) do
        throwError "unexpected axioms {decl}: {ax}"
      total := total + 1
  logInfo m!"{total} declarations across {mods.length} modules"
