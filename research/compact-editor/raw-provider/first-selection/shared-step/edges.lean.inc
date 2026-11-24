open Lean in
run_meta do
  let env ← getEnv
  let project (mod : Name) := mod.getRoot == `Editor ||
    [`Main, `Audit, `OneInput, `Snapshot, `Published, `FlagFile, `ClearedWord, `NoSort,
      `ClearFile, `Warning, `AbiFile].contains mod
  let owner (n : Name) := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
  let some path ← IO.getEnv "DECL_ENDPOINTS" | throwError "missing destination"
  let h ← IO.FS.Handle.mk path .write
  let api ← if let some file ← IO.getEnv "DECL_TYPES" then some <$> IO.FS.Handle.mk file .write else pure none
  for (name, info) in env.constants.toList do
    let some mod := owner name | continue
    unless project mod do continue
    if let some api := api then
      api.putStrLn (Json.arr #[toJson name.toString, toJson (reprStr info.type)]).compress
    let deps := info.getUsedConstantsAsSet.toList.filter fun n => (owner n).any project
    let range ← findDeclarationRanges? name
    let span := range.map fun r => s!"{r.range.pos.line},{r.range.endPos.line}"
    h.putStrLn <| String.intercalate "\t" [mod.toString, name.toString, (privateToUserName name).toString,
      span.getD "-", String.intercalate " " (deps.map toString)]
