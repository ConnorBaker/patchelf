import PivotFile
open Editor Header Dynamic VersionPivot

/-- The exact file grant, the earlier pure grant and the candidate are checked independently. -/
def runPivotControls (cases : List (String × Bool × Nat)) : IO Unit := do
  for (path,expectsPivot,expectedPointer) in cases do
    let src ← IO.FS.readBinFile path
    let requested := "$ORIGIN/new"
    let certificate := file? src requested
    let pureGrant := fromOriginal? src requested.toUTF8
    unless certificate.isSome == expectsPivot && pureGrant.isSome == expectsPivot do
      throw (IO.userError s!"source condition disagrees on {path}")
    let out ← IO.ofExcept <| ResolutionCache.edit src (fun _ => pure true) (fun b =>
      edit b (setSearchPath false requested.toUTF8) none)
    if let some tool ← IO.getEnv "VERSION_PIVOT_EDITOR" then
      let actual := path ++ ".public"
      IO.FS.writeBinFile actual src
      let run ← IO.Process.output {cmd := tool, args := #["--set-rpath",requested,actual]}
      unless run.exitCode == 0 && (← IO.FS.readBinFile actual) == out do throw (IO.userError s!"public argv mismatch on {path}")
    else IO.FS.writeBinFile (path ++ ".public") out
    let f := format src
    let table ← IO.ofExcept (f.read out (64+2*56+8) 8)
    let ptr ← IO.ofExcept (f.read out (table+14*16+8) 8)
    unless ptr == expectedPointer do throw (IO.userError "different VERSYM selection")
    for ws in [pureGrant.map (·.writes),certificate.map (·.grant.writes)].reduceOption do
      unless emit src ws == out do throw (IO.userError "different publication")
    IO.println s!"{path}: source pivot {certificate.isSome}, ordinary VERSYM {ptr}, size {out.size}"

#eval show IO Unit from do
  let some root ← IO.getEnv "VERSION_PIVOT_INPUTS" | throw (IO.userError "missing VERSION_PIVOT_INPUTS")
  let startup := (← IO.getEnv "VERSION_PIVOT_STARTUP") == some "1"
  let cases := [("9",true,766),("10",true,766),("pointer-1",true,766),("pointer0",false,0x1fe8c),
    ("lost",!startup,if startup then 0x1fe8c else 766),
    ("gained",!startup,if startup then 0x1fe8c else 0x1fe7c),("neighbor",true,766),("separate",false,0x1fe8c)]
  runPivotControls (cases.map fun (n,expected,ptr) => (root ++ "/" ++ n,expected,ptr))
