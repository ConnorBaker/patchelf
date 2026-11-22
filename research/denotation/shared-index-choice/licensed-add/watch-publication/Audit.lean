import FileResult
import Lean
open Lean
run_elab do
  let modules := [`Accepted, `Compact, `Earlier, `Election, `FileResult, `FirstOffer, `FreshAdd, `IndexWindows, `NamedValidation, `ObjectAcquisition, `ObjectFrames, `ObjectOriginal, `ObjectSupport, `Objects, `Ordinary, `Original, `OriginalResources, `Prepare, `PublicBytes, `Refused, `RejectSource, `Selected, `Selection, `SelectorKeys, `Source, `StoredSource, `Versions, `VirtualRecord]
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut theorems := 0
  for (name,decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[index.toNat]!
    unless modules.contains owner do continue
    roots := roots.push name
    if decl.isUnsafe then throwError "unsafe declaration {owner} {name}"
    counts := counts.insert owner (counts[owner]?.getD 0 + 1)
    if decl matches .thmInfo _ then theorems := theorems + 1
  let (_, transitive) := ((roots.forM CollectAxioms.collect).run env).run {}
  if transitive.axioms.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
    throwError "unexpected axiom {transitive.axioms}"
  unless modules.all counts.contains do throwError "missing imported module"
  logInfo m!"{counts.size} modules, {counts.toList.map Prod.snd |>.sum} declarations, {theorems} theorems, axioms {transitive.axioms}"
