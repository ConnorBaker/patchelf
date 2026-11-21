import FittingPublic
open Patchelf.Elf ClassView StoredNeeded MipsStationary
def main (args : List String) : IO Unit := do
  let [srcFile,folder] := args | throw (IO.userError "source and output directory")
  let src ← IO.FS.readBinFile srcFile
  for (name,req) in [("twelve","$ORIGIN/libs".toUTF8),("eleven","$ORIGIN/lib".toUTF8),
    ("empty",ByteArray.empty),("embedded",ByteArray.mk #[97,0,255]),("leading",ByteArray.mk #[0,255]),
    ("thirteen","$ORIGIN/libss".toUTF8)] do
    IO.FS.writeBinFile (folder ++ "/" ++ name ++ ".req") req
    match qualify src req 4096 with
    | .error why => IO.println s!"{name} refused {why}"
    | .ok p =>
      let out := emit src [(p.slot,p.patch)]
      IO.FS.writeBinFile (folder ++ "/" ++ name ++ ".out") out
      let actual := setClassPath src req true none 4096 false
      let checked := (view out).bind (·.stringRoles out)
      IO.println s!"{name} source qualified, normal match {actual.toOption == some out}, visible {repr (visible req).toList}, fresh roles {checked.toOption == some (requested req p.old)}, bytes {repr p.patch.toList}"
