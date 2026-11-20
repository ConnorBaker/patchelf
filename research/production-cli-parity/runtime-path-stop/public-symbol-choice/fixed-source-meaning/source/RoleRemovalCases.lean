import SourceRoleRemoval
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.RuntimePathStop Patchelf.CLI

def main (args : List String) : IO Unit := do
  let root :: paths := args | throw (IO.userError "output dir then ELF inputs")
  IO.FS.createDirAll root
  for (srcPath,i) in paths.zipIdx do
    let src ← IO.FS.readBinFile srcPath
    let decision := match fixedRoleInputs src with
      | .ok _ => "admitted"
      | .error reason => "declined " ++ reason
    let pureOut := remove src
    let preferred := do chooseRemoval src (← pathNameSource src) pureOut
    let fast := do chooseRemoval src (← pathNameSource src) (StoredRunpath.removePreferred src)
    let mut labels := #[]
    for (role,result) in [("fixed",pureOut),("phase",preferred),("fast",fast)] do
      match result with
      | .error e => labels := labels.push (role ++ ": " ++ e)
      | .ok dst =>
        IO.FS.writeBinFile (System.FilePath.mk root / (toString i ++ "-" ++ role)) dst
        match pathNameRoles src,pathNameRoles dst with
        | .ok (some m),.ok (some n) =>
          labels := labels.push (if n == m.withoutPaths then "equal" else "changed")
        | _,_ => labels := labels.push "inactive or error"
    IO.println <| String.intercalate "\t" ([toString i,srcPath,decision] ++ labels.toList)
