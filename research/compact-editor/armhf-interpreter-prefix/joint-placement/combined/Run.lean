import Main
open Editor
#print axioms Editor.Dynamic.EOFPool.finish
#print axioms Editor.Dynamic.EOFPool.checked
#print axioms CommandLaw.joined
#print axioms CommandLaw.Joined.publication
private def runCheck : IO Unit := do
  let some root ← IO.getEnv "JOINED_TEST" | throw (IO.userError "missing experiment")
  let source ← IO.FS.readBinFile (root ++ "/tail/source")
  let interp := "/lib/ld-linux-aarch64.so.1".toUTF8
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let got ← IO.ofExcept (CommandLaw.joined source interp path)
  IO.FS.writeBinFile (root ++ "/checks/derived") got.out
  IO.FS.writeBinFile (root ++ "/checks/derived-mid") got.mid
  IO.println s!"exact ordinary intermediate={got.mid.size}, final={got.out.size}"
  let note ← IO.FS.readBinFile (root ++ "/checks/note")
  let feasible ← IO.ofExcept (WindowFile.source note interp (some 4096))
  if WindowFile.noEarlier note interp feasible.s feasible.ps feasible.r then
    throw (IO.userError "earlier policy should win")
  let later := Header.emit note (feasible.ws++feasible.after)
  let actual ← IO.ofExcept (Interpreter.set note interp (some 4096))
  if actual != later then throw (IO.userError "note-only near control should still choose fresh")
  IO.println s!"zero note: chosen={actual.size}, noEarlier=false, same fresh bytes"
  match CommandLaw.joined note interp path with
  | .ok _ => throw (IO.userError "earlier winner qualified")
  | .error e => IO.println s!"note-control: {e}"
  let alternate ← IO.FS.readBinFile (root ++ "/checks/before-spare")
  let s ← IO.ofExcept (Interpreter.site alternate)
  let rows ← IO.ofExcept (Interpreter.rows alternate true)
  let ph ← IO.ofExcept (Interpreter.firstInterp rows)
  let r ← IO.ofExcept (Interpreter.room alternate interp s rows ph)
  let (ws,tail) ← IO.ofExcept (Interpreter.freshPlan alternate interp s rows r ph (some 4096))
  let fresh := Header.emit alternate (ws++tail)
  for reader in [Interpreter.named,Interpreter.printName,Interpreter.runtime,Interpreter.mappedName] do
    if (← IO.ofExcept (reader fresh)) != interp then throw (IO.userError "infeasible alternate")
  let chosen ← IO.ofExcept (Interpreter.set alternate interp (some 4096))
  if chosen == fresh then throw (IO.userError "earlier success should change intermediate")
  IO.println s!"alternate: winning={chosen.size}, feasible fresh={fresh.size}"
  let different ← IO.FS.readBinFile (root ++ "/checks/alt-role")
  let q ← IO.ofExcept (Dynamic.eofPool got.mid path)
  match q.checked different (some 4096) with
  | .ok _ => throw (IO.userError "changed pre-interpreter role silently passed")
  | .error e => IO.println s!"supplied different baseline: {e}"
#eval runCheck
