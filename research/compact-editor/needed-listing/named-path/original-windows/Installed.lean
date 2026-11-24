import NixPackage
open Editor NixFixup
#eval show IO Unit from do
  let root := (← IO.getEnv "INSTALLED_CASES").get!
  for name in ["patchelf","zlib","sqlite"] do
    let src ← IO.FS.readBinFile (root ++ "/" ++ name)
    let expected ← IO.FS.readBinFile (root ++ "/" ++ name ++ ".out")
    let some names ← IO.ofExcept (Dynamic.pathNames? src) | throw (IO.userError "no named rows")
    let [old] := Wheel.selected names 29 | throw (IO.userError "one RUNPATH required")
    let journal ← IO.mkRef (#[] : Array (ByteArray × Bool))
    let _ ← SearchPath.shrink (fun path => do
      let yes ← SearchPath.provider src path
      journal.modify (·.push (path,yes))
      return yes) old (Wheel.selected names 1) []
    let seen := (← journal.get).toList
    let eligible := fun path => (seen.lookup path).getD false
    for _ in [:7] do
      let start ← IO.monoNanosNow
      let some ⟨plan,_,_⟩ := construct (m := Id) src eligible () | throw (IO.userError s!"declined {name}")
      let finish ← IO.monoNanosNow
      unless plan.assignment.bytes == expected && expected != src do throw (IO.userError "changed output mismatch")
      let writes := match plan.assignment with | .change ws .. => ws.map fun (w : Nat × ByteArray) => (w.1,w.2.size) | .keep .. => []
      IO.println s!"{name} {src.size} {writes} {finish-start}"
