import DataRoles
open Patchelf Elf CLI PackageRpath.Publication
def main (args : List String) : IO UInt32 := do
  let [mode,file,request,dest] := args | throw (IO.userError "normal|reject SOURCE REQUEST DEST")
  let a := forceArgs request.toUTF8 dest #[file]
  let cfg : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  Log.setEnabled true
  let stream ← IO.getStderr
  let put (s : String) : IO Unit := do
    if mode == "reject" && s.contains "using class-indexed DYNAMIC path realization" then
      throw (IO.userError "class message rejected")
    stream.putStr s
  try
    IO.withStderr {stream with putStr:=put} (flagFile a cfg ⟨file⟩)
    return 0
  catch e =>
    IO.println s!"flagFile returned {e}"
    return 1
