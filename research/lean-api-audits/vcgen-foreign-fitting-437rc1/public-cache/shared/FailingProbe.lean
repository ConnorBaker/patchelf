import Editor.ResolutionSearch

open Editor.ResolutionSearch

private abbrev Replay := ExceptT String (StateM (Array String))

private def event (s : String) : Replay Unit := modify (·.push s)
private def hint (dir : ByteArray) : Replay Bool := do
  event ("hint " ++ String.fromUTF8! dir)
  return false

private def readable (file : ByteArray) : Replay Bool := do
  event ("read " ++ String.fromUTF8! file)
  if file == "/a/y".toUTF8 then throw "read failed"
  return true

private def names := [(1,"x".toUTF8),(1,"y".toUTF8),(29,"/a:/b".toUTF8)]
private def failedInOrder : Bool :=
  match (resolve hint readable names (some (fun _ => event "log"))).run.run #[] with
  | (.error reason, events) => reason == "read failed" && events == #["hint /a", "read /a/x", "read /a/y"]
  | _ => false

#guard failedInOrder
