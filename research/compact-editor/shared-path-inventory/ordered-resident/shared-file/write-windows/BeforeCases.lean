import Inclusion
open Editor Header Dynamic in
#eval show IO Unit from do
  let some dir ← IO.getEnv "CONTROL_DIR" | throw (IO.userError "missing controls")
  let new ← IO.FS.readBinFile (dir++"/new")
  let req := replaceNeeded [("libfirst.so".toUTF8,new)]
  for kind in ["short","grown"] do
    let src ← IO.FS.readBinFile (dir++"/"++kind++".so")
    let bin ← IO.FS.readBinFile (dir++"/"++kind++"-out.so")
    let old := BeforeWheel.withNames src req fun _ ws _ _ _ => some ws
    let now := Wheel.withNames src req fun _ ws _ _ _ => some ws
    unless now.any (fun ws => emit src ws == bin) do throw (IO.userError "wrong assignment")
    if kind == "grown" && old.isSome then throw (IO.userError "previously admitted growth?")
    IO.println s!"{kind}: earlier={old.isSome} new={now.isSome}"
