import Lean
import Patchelf.Elf.ByteRoundtrip
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut rows := #[]
  for mod in [`Patchelf.Elf.ByteLevel,`Patchelf.Elf.ByteRoundtrip] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    for (n, info) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let axioms ← collectAxioms n
        let kind := match info with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | _ => "other"
        let value := match info with
          | .defnInfo v => reprStr v.value
          | _ => ""
        rows := rows.push <| Json.mkObj [
          ("name",toJson n.toString),("private",toJson (isPrivateName n)),
          ("levels",toJson (info.levelParams.map Name.toString)),
          ("type",toJson (reprStr info.type)),("kind",toJson kind),
          ("value",toJson value),("axioms",toJson (axioms.map Name.toString))]
  IO.FS.writeFile "exports.json" (Json.arr rows).compress
