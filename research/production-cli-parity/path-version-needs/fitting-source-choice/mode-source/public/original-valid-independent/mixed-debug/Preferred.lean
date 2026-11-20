import Patchelf.CLI.Flags
open Patchelf.CLI Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected source")
  let input ← IO.FS.readBinFile file
  let raw := "$ORIGIN/providers".toUTF8
  let some roles ← IO.ofExcept (ClassView.pathNameSource input) | throw (IO.userError "no source roles")
  for force in [false,true] do
    let a : FlagArgs := {
      flags := (if force then ["--force-rpath"] else [])
      values := [("--set-rpath", .inr raw),("--output", .inl "result")] }
    try
      let out ← ordinaryPathOutput a {forceRpath := force} input true
      let status := (PathOccurrences.checkOrRepair input roles raw force out).map fun _ => ()
      IO.println <| repr (force, a.ordinaryPathSet, input == out, status)
    catch e => IO.println s!"{force} ordinaryPathOutput: {e}"
