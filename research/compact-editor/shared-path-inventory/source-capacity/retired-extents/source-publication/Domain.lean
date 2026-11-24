import Case
open Editor Header Dynamic Released

def testDomains (extra : Bool) (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let provider := file.endsWith "/provider.so"
    let target := if provider then "$ORIGIN/new" else if file.contains "shadow" then String.ofList (List.replicate 55 'z') else "a_very_big_rpath_that_is_larger_than_original"
    let req := setSearchPath false target.toUTF8
    let ns ← IO.ofExcept (pathNames? src true)
    let p := construct src req
    let ok := publication src target
    IO.println s!"{System.FilePath.fileName file} tags={ns.map (List.map Prod.fst)} construct={p.isSome} named={p.any (fun plan => (named src plan.writes plan.areas target.toUTF8).isSome)} publication={ok.isSome} extents={ok.map (fun ev => (subscribed ev.plan).map Area.len)}"
    if provider then
      unless (ok.isSome == extra) && ns.any (fun names => names.any (fun r => r.1 == 1)) do throw (IO.userError "expected dependency-bearing control")
    else
      let some result := ok | throw (IO.userError "original file did not certify")
      unless (observed result.plan).isSome do throw (IO.userError "former extent did not certify")
      IO.FS.writeBinFile (file ++ ".stage") (emit src result.plan.writes)

def checkDomains : IO Unit := do
  let some dir ← IO.getEnv "RELEASED_INPUTS" | throw (IO.userError "set RELEASED_INPUTS")
  let extra := (← IO.getEnv "RELEASED_MORE").isSome
  testDomains extra (["original-0","original-4","original-14","original-shadow-0","original-shadow-1","provider"].map fun name => dir ++ "/" ++ name ++ ".so")
#eval checkDomains
