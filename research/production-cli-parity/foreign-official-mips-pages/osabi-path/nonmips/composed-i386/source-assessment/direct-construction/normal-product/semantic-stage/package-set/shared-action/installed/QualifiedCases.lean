import SourceClient
open Patchelf.Elf.ClassView I386Construction
private def check : IO Unit := do
  let text := "$ORIGIN/libs"
  for (file,force,linux) in [("../../source.elf",false,false),("../../join/200-200-200",true,true)] do
    let src ← IO.FS.readBinFile file
    let result ← IO.ofExcept (mainCommand src text linux force)
    have request : RoleRequest src result.val (some (if force then 15 else 29,text.toUTF8)) [] pathStringTag :=
      result.property.package.roles
    let reopened := checkPathStringRoles src result.val (some (if force then 15 else 29,text.toUTF8)) [] pathStringTag
    let _ : reopened = .ok () := request.checked
    unless reopened.isOk do throw (IO.userError "ordinary nine-tag result")
    IO.println s!"{file} {result.val.size} nine-tag SET"
#eval check
