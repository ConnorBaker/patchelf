import Lean
import Patchelf.Elf.GrowEOF
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut rows := #[]
  for mod in [`Patchelf.Elf.LayoutEngine,`Patchelf.Elf.GrowEOF] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    for (n, info) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let axioms ← collectAxioms n
        rows := rows.push <| Json.mkObj [
          ("name",toJson n.toString),("module",toJson mod.toString),
          ("private",toJson (isPrivateName n)),("internal",toJson n.isInternal),
          ("levels",toJson (info.levelParams.map Name.toString)),
          ("type",toJson (reprStr info.type)),("axioms",toJson (axioms.map Name.toString))]
  IO.FS.writeFile "exports.json" (Json.arr rows).compress
