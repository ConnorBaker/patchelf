import OwnerPrior
open Editor Dynamic
#eval show IO Unit from do
  let dir := (← IO.getEnv "PACKAGE").get!
  let long := "$ORIGIN/a-longer-provider-directory"
  for (file,out,text,accepted,strict) in [
      ("import","fit-runpath","$ORIGIN/new",true,true), ("import","grow-runpath",long,true,true),
      ("agree","agree-runpath",long,true,false), ("refuse","refuse-runpath",long,false,false)] do
    let read := fun file => IO.FS.readBinFile (dir++"/"++file++".so")
    let src ← read file
    let final ← read out
    let some ns ← IO.ofExcept (pathNames? src true) | throw (IO.userError "source")
    let answer := (Fit.qualify src text).toOption.map Subtype.val
    let prior := (Fit.beforeQualify src text).toOption.map Subtype.val
    let shrink := NixFixup.construct src (fun _ => pure true : ByteArray → StateM Unit Bool) ()
    let required := FitPath.assignment src text.toUTF8 ns
    let raw ← IO.ofExcept (edit src (setSearchPath false text.toUTF8))
    unless answer.isSome == accepted && (answer == some final) == accepted &&
        (prior == some final) == strict && prior.isSome == strict && required.isSome == strict &&
        shrink.isSome == strict && ((pathNames? src).toOption.isSome == strict) do
      throw (IO.userError s!"public admission or bytes on {file}/{out}")
    if accepted then
      unless raw == final do throw (IO.userError "raw differs from published")
    else
      unless (String.fromUTF8? ((← IO.ofExcept (printPath? raw)).getD .empty)) == some ("x"++(text.drop 1).toString) do
        throw (IO.userError "raw changed named spelling")
    IO.println s!"{file}/{out} prior={prior.isSome} SET={answer.isSome} exact={answer == some final} SHRINK={shrink.isSome}"
