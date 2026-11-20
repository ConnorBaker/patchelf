import Lean
import OriginalNativeSet
import RoleEquivalence
import MainNeeded
import StoredSonameCommand
open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`SonameProjection, `SonameRelocations, `StoredPathRole, `NativeHeaderFrame, `NativeExtents, `NativeImage, `NativeContent, `NativeDynamic, `NativeFile, `NativeValidation, `NativeSetFile, `OriginalNativeSet, `RoleEquivalence, `NeededAction, `RemovalAction, `CommandSource, `LinkedVerdef, `RunCommand, `PublicNeeded, `MainNeeded, `RuntimeVerdef, `SonameRows, `StoredSonameEffect, `StoredSonameSource, `StoredSonameCommand]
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
