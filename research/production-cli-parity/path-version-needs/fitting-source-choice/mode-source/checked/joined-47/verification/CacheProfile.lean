import ModeOutcome
open Patchelf.Elf Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  let [source, request, output] := args | throw (IO.userError "expected source, requested spelling and fresh output")
  let src ← IO.FS.readBinFile source
  let raw ← IO.FS.readBinFile request
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  match checked {} src raw pe.elf with
  | .error why => IO.println s!"source-declined: {why}"
  | .ok ⟨plan,_⟩ =>
    let out := Patchelf.Elf.StoredNeeded.emit src plan.words
    IO.FS.writeBinFile output out
    IO.println (repr ("qualified", plan.words.map (fun w => (w.1.pos,w.1.len))))
