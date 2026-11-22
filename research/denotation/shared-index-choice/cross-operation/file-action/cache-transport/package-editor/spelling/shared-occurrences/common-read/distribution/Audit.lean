import Lean
import SourceFile
import CachePublication
import LiteralSpelling
import Patchelf.Main
open Lean

run_elab do
  let env ← getEnv
  let owners := [`CacheEntry, `CacheWords, `CacheFileSource, `SourceFile, `OriginalSelection,
    `StoredPriority, `Original, `UsefulImage, `SourceRequest, `SpellingRows,
    `SpellingMapped, `SpellingSections, `SpellingRoleEffect, `SpellingFile, `SpellingFileSource, `LiteralSpelling]
  let expected := [21,45,68,54,10,23,48,22,61,40,48,41,60,31,43,67]
  for (owner, expectedCount) in owners.zip expected do
    let mut count := 0
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != owner then continue
      let axs ← collectAxioms name
      if decl.isUnsafe || axs.any (fun a => ![`propext, `Quot.sound, `Classical.choice].contains a) then
        throwError "unexpected declaration {name} {axs}"
      count := count + 1
    if count != expectedCount then throwError "{owner} has {count} declarations, expected {expectedCount}"
    logInfo m!"{owner} {count}"
