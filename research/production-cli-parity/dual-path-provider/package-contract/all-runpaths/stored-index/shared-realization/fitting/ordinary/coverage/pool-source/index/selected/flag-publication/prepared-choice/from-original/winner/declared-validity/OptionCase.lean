import DataRoles
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [f,dest,mode] := args | throw (IO.userError "SOURCE DEST MODE")
  let forced := mode=="force"
  let flags := if forced then ["--force-rpath"] else []
  let a : FlagArgs := {flags, values:=[("--output",.inl dest),("--set-rpath",.inr "RIGIN".toUTF8)],files:=#[f]}
  flagFile a {forceRpath:=forced,outputPath:=some ⟨dest⟩} ⟨f⟩
