import Single
open Patchelf Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let [file,oldOut,newOut,mode] := args | throw (IO.userError "SOURCE OLD NEW MODE")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original")
  let raw := "$ORIGIN/../lib".toUTF8 ++ ⟨#[0,255,7]⟩
  for (label,mover,dst) in [("staged",MappedPathSet.moveRawPool,oldOut),("single",Single.moveRawPool,newOut)] do
    match mover src s raw (mode=="force") with
    | .error why => IO.println s!"{label} mover: {why}"
    | .ok out =>
      match checkRaw src s raw (mode=="force") out with
      | .error why => IO.println s!"{label} counted: {why}"
      | .ok _ => IO.FS.writeBinFile dst out; IO.println s!"{label} counted ok"
