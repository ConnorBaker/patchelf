import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [src,reached,swapped] := argv | throw (IO.userError "arguments")
  let before ← IO.FS.readBinFile src
  let stage ← IO.FS.readBinFile reached
  let out ← IO.FS.readBinFile swapped
  let raw := "$ORIGIN/../lib/long-directory-name".toUTF8
  let name := "freshalias".toUTF8
  let a : FlagArgs := {flags := ["--force-rpath"], values := [("--set-soname",.inr name),("--set-rpath",.inr raw)]}
  let some roles ← IO.ofExcept (pathNameSource stage) | throw (IO.userError "missing source roles")
  IO.println s!"final flags accept={(flagBytes a {forceRpath := true} before out).isOk}"
  IO.println s!"reached path accepts={(PathOccurrences.check stage roles raw true out).isOk}"
