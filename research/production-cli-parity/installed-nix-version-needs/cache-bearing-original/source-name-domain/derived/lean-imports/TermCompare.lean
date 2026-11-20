import Lean
open Lean
private def openAt (dirs common : List String) (original : SearchPath) : IO Environment := do
  searchPathRef.set ((dirs++common).map (fun (p : String) => System.FilePath.mk p) ++ original)
  importModules #[{ module := `OriginalResourceCommand }] {}

def main (args : List String) : IO Unit := do
  let [before,after,shared] := args | throw (IO.userError "expected three compiled imports directories")
  initSearchPath (← findSysroot)
  let original ← searchPathRef.get
  let a ← openAt [before] [shared] original
  let b ← openAt [after,before] [shared] original
  unless (a.find? `Patchelf.Research.ForceRole.ReferenceCells.judge).isSome &&
      (b.find? `Patchelf.Research.ForceRole.ReferenceCells.judge).isNone do
    throw (IO.userError "expected different comparator import membership")
  let mut todo := [`CacheFitImage.qualifyCommand,`CacheFitImage.literal_of_source]
  let mut visited : NameSet := {}
  repeat
    let n::tail := todo | break
    todo := tail
    if visited.contains n then continue
    visited := visited.insert n
    let some left := a.find? n | throw (IO.userError s!"missing original {n}")
    let some right := b.find? n | throw (IO.userError s!"missing selected {n}")
    unless left.type == right.type && left.value? true == right.value? true && left.levelParams == right.levelParams do
      throw (IO.userError s!"different type, value or universe parameters at {n}")
    todo := left.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"{visited.size} reachable constant types, values and universe lists agree"
