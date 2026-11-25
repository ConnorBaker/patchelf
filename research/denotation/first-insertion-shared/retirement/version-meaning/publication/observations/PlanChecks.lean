import RootPath
import Editor.FirstRunpath
open Editor Header
private def checkPlan (srcName outName symbol : String) : IO Unit := do
  let src ← IO.FS.readBinFile srcName
  let out ← IO.FS.readBinFile outName
  let req := (← IO.FS.readFile "request").toUTF8
  let r ← IO.ofExcept (CallbackSource.acquire src req)
  let b := r.base src
  let answer := VersionObservation.preserved src b r.writes symbol.toUTF8
  let bounded := BoundedRoot.changed src b r.writes req
  unless emit b r.writes == out && answer.isSome && bounded.isSome do
    throw (IO.userError s!"{srcName} actual plan or a retained reader differs")
  IO.println s!"{srcName} {symbol} writes={r.writes.length} output={out.size}"
#eval checkPlan "vexe-lld" "callback-edited" "exported_api"
#eval checkPlan "renamed-original" "renamed-callback" "portable_package_api"
