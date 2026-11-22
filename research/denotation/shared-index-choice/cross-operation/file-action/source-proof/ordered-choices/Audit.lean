import Lean
open Lean
def audit (mods : List Name) : CoreM (List String) := do
  let env ← getEnv
  mods.mapM fun mod => do
    let mut counts := (0,0)
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      counts := (counts.1 + 1, counts.2 + if decl matches .thmInfo _ then 1 else 0)
    return s!"{mod} {counts.1} declarations, {counts.2} theorems"
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module:=`SourceFile}] {} (level:=.private)
  for msg in ← (audit [`OrderedOffers,`SourceFile]).toIO' {fileName:="<audit>",fileMap:=FileMap.ofString ""} {env} do IO.println msg
