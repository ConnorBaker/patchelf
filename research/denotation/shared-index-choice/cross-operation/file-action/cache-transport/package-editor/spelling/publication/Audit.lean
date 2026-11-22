import Lean
import SourceFile
import CachePublication
import LiteralSpelling
open Lean

run_elab do
  let env ← getEnv
  let owners := [`CacheEntry, `CacheWords, `CacheFileSource, `SourceFile, `OriginalSelection,
    `StoredPriority, `Original, `UsefulImage, `PoolWords, `SourceRequest, `SpellingRows,
    `SpellingMapped, `SpellingSections, `SpellingRoleEffect, `SpellingFile, `SpellingFileSource, `LiteralSpelling]
  for owner in owners do
    let mut count := 0
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != owner then continue
      let axs ← collectAxioms name
      if decl.isUnsafe || axs.any (fun a => ![`propext, `Quot.sound, `Classical.choice].contains a) then
        throwError "unexpected declaration {name} {axs}"
      count := count + 1
    if count == 0 then throwError "missing module {owner}"
    logInfo m!"{owner} {count}"
