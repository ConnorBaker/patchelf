import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

/-- Compare the SONAME checker with actual final preparation on each supplied file. -/
def main (paths : List String) : IO Unit := do
  let src ← IO.FS.readBinFile paths[0]!
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "original name roles missing")
  let name := "libedited.so".toUTF8
  let a : FlagArgs := {values := [("--set-soname",.inr name),("--output",.inl "out")], files := #["original"]}
  for path in paths.drop 1 do
    let b ← IO.FS.readBinFile path
    match checkSoname src roles name b with
    | .ok _ => IO.println "SONAME true"
    | .error e => IO.println s!"SONAME error {e}"
    match pathOrNeededBytes a {outputPath := some "out"} src b with
    | .ok (out,_) =>
      IO.FS.writeBinFile (path++".ready") out
      IO.println s!"prepared same={out == b}"
    | .error e => IO.println s!"prepare error {e}"
