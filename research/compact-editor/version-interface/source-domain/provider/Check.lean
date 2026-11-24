import Provider
open Editor Header

#eval show IO Unit from do
  let some source ← IO.getEnv "SOURCE" | throw (IO.userError "missing SOURCE")
  let some name ← IO.getEnv "NAME" | throw (IO.userError "missing NAME")
  let some before ← IO.getEnv "INTERMEDIATE" | throw (IO.userError "missing INTERMEDIATE")
  let final ← IO.getEnv "EXPECTED"
  let src ← IO.FS.readBinFile source
  let some first := OrderedNames.sonameFile src name | throw (IO.userError "SONAME source refused")
  let mid := emit src first.val.1
  unless mid == (← IO.FS.readBinFile before) do throw (IO.userError "intermediate byte difference")
  match final, WheelProvider.construct src name with
  | none, none => IO.println "SONAME admitted, composite refused"
  | some dest, some value =>
    unless first.val.1 == value.val.1 do throw (IO.userError "SONAME schedule difference")
    let out := emit mid value.val.2
    unless out == (← IO.FS.readBinFile dest) do throw (IO.userError "final byte difference")
    IO.println s!"{value.val.1.map (fun (i,b) => (i,b.size))} then {value.val.2.map (fun (i,b) => (i,b.size))}"
  | _, _ => throw (IO.userError "unexpected eligibility")
