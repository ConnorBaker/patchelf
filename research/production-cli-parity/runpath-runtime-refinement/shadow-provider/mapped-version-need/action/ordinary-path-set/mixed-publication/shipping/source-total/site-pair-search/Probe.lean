import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  let p := "$ORIGIN/a".toUTF8
  let ns := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
  for file in args do
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (elect src) | throw <| IO.userError "role"
    IO.println (mixedPathPlan src p ns s |>.map (fun w => w.val.map fun (s,b) => (s.pos,b.data.toList)) |> repr)
    match mixedPathSpelling src p ns with
    | .error e => IO.println s!"FAIL: {e}"
    | .ok out => IO.FS.writeBinFile (file++".out") out; IO.println "checked"
