import RoomCommand
open Patchelf Elf ClassView CLI I386Construction
def checkCommands : IO Unit := do
  for file in ["200-200-200","208-240-200","base.elf"] do
    let src ← IO.FS.readBinFile file
    for (force,linux) in [(false,false),(true,true)] do
      let result := if file=="base.elf" then (mainCommand src "$ORIGIN/libs" linux force).map Subtype.val else (roomCommand src "$ORIGIN/libs" linux force).map Subtype.val
      match result with
      | .error e => throw <| IO.userError (file++": "++e)
      | .ok out =>
        let dest := file++(if force then ".linux" else ".sysv")
        let mode := if force then ["--force-rpath"] else []
        let abi := ["--set-os-abi",if linux then "Linux" else "SYSV"]
        let set := ["--set-rpath","$ORIGIN/libs"]
        let args := mode ++ (if force then abi++set else set++abi) ++ ["--output",dest,file]
        let status ← _root_.main args
        let actual ← IO.FS.readBinFile dest
        unless status==0 && actual==out do throw <| IO.userError s!"different result {file} {status}"
        IO.println s!"{file} {force} {linux} {status} {actual.size}"
#eval checkCommands
