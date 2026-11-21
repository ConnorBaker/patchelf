import Lean
open Lean

private def loadAt (dirs : String) (sdk : SearchPath) : IO Environment := do
  searchPathRef.set ((dirs.splitOn ":").map System.FilePath.mk ++ sdk)
  importModules #[{module := `Admission}] {}

def main (argv : List String) : IO Unit := do
  let [oldDirs, newDirs] := argv | throw (IO.userError "expected old and new import paths")
  initSearchPath (← findSysroot)
  let sdk ← searchPathRef.get
  let old ← loadAt oldDirs sdk
  let final ← loadAt newDirs sdk
  let mut todo := [`OsAbiCheck.qualifiedBytes]
  let mut seen : NameSet := {}
  repeat
    let k :: rest := todo | break
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    let some a := old.find? k | throw (IO.userError s!"absent old {k}")
    let some b := final.find? k | throw (IO.userError s!"absent final {k}")
    unless a.type == b.type && a.levelParams == b.levelParams && a.value? true == b.value? true do
      throw (IO.userError s!"different qualified computational dependency {k}")
    todo := a.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"{seen.size} reachable qualifier declarations have identical types, levels and available bodies"
