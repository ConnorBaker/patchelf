import Provider
open Editor Header Dynamic
#eval show IO Unit from do
  let some root ← IO.getEnv "PACKAGES" | throw (IO.userError "PACKAGES missing")
  let old := (← IO.getEnv "BEFORE").isSome
  let long := "libreloc" ++ String.ofList (List.replicate 171 'q') ++ ".so.1"
  for label in ["1740","1800","growing-runpath","equal-at-target","different-at-target"] do
    let split := label.endsWith "-target"
    let wanted := if split then "libanswer.so" else long
    let src ← IO.FS.readBinFile (root++"/"++label++"/original.so")
    let out ← IO.FS.readBinFile (root++"/"++label++"/quiet.so")
    let base := Wheel.withNames src (OrderedNames.setName wanted.toUTF8) fun _ ws _ _ _ => some ws
    let arm := OrderedNames.sonameFile src wanted
    let provider := WheelProvider.construct src wanted
    let expected := label != "different-at-target" && (!old || (label != "1800" && label != "growing-runpath"))
    unless base.isSome && arm.isSome == expected do throw (IO.userError s!"unexpected {label} admission")
    let originalNamed := if split then "shared.so" else "libplain.so.1"
    let originalLinked := if split then "client.so" else "libplain.so.1"
    unless (soname src).toOption == some (some originalNamed.toUTF8) &&
      (soname src true).toOption == some (some originalLinked.toUTF8) do throw (IO.userError "source readings")
    if let some x := arm then
      unless emit src x.val.1 == out && x.val.2 == some originalNamed.toUTF8 &&
        (soname out).toOption == some (some wanted.toUTF8) && (soname out true).toOption == some (some wanted.toUTF8)
        do throw (IO.userError "SONAME assignment/readings")
    if !split then
      unless provider.isSome == expected do throw (IO.userError "provider admission")
      if let some p := provider then
        let actual ← IO.FS.readBinFile (root++"/"++label++"/compound.so")
        unless emit src p.val.1 == out && emit out p.val.2 == actual &&
          ((out != actual) == (label == "growing-runpath")) do throw (IO.userError "provider writes")
    IO.println s!"{label}: linked-choice {base.isSome}, standalone {arm.isSome}, composite {provider.isSome}"
