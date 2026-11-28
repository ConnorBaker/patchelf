import PivotFile
open Editor Header Dynamic VersionPivot

/-- Last argument is the enrolled VERSYM pointer (a known feasible key-exchange outside the pivot theorem). -/
def runPivotControls (paths : List String) : IO Unit := do
  unless paths.length == 4 do throw (IO.userError "pass the nine-/ten-byte sources, pointer neighbor and pointer subscriber")
  for (path,i) in paths.zipIdx do
    let src ← IO.FS.readBinFile path
    let requested := "$ORIGIN/new"
    let certificate := file? src requested
    unless certificate.isSome == (i < 3) do throw (IO.userError s!"source condition disagrees on {path}")
    let out ← IO.ofExcept <| ResolutionCache.edit src (fun _ => pure true) (fun b =>
      edit b (setSearchPath false requested.toUTF8) none)
    if let some tool ← IO.getEnv "VERSION_PIVOT_EDITOR" then
      let actual := path ++ ".public"
      IO.FS.writeBinFile actual src
      let run ← IO.Process.output {cmd := tool, args := #["--set-rpath",requested,actual]}
      unless run.exitCode == 0 && (← IO.FS.readBinFile actual) == out do throw (IO.userError s!"public argv mismatch on {path}")
    let f := format src
    let ptr ← IO.ofExcept (f.read out 65400 8)
    if let some witness := certificate then
      unless emit src witness.grant.writes == out && ptr == 766 do throw (IO.userError "different publication")
    else
      unless src.extract 65400 65408 == out.extract 65400 65408 do throw (IO.userError "enrolled pointer changed")
    IO.println s!"{path}: source pivot {certificate.isSome}, ordinary VERSYM {ptr}, size {out.size}"

#eval show IO Unit from do
  let some root ← IO.getEnv "VERSION_PIVOT_INPUTS" | throw (IO.userError "missing VERSION_PIVOT_INPUTS")
  runPivotControls (["9","10","pointer-1","pointer0"].map fun n => root ++ "/" ++ n)
