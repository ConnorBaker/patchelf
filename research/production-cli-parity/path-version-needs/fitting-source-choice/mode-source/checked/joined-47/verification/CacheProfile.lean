import ModeOutcome
open Patchelf.Elf Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  let [source,request] := args | throw (IO.userError "expected source and raw requested spelling")
  let src ← IO.FS.readBinFile source
  let raw ← IO.FS.readBinFile request
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  match checked {} src raw pe.elf with
  | .error why => IO.println s!"source-declined: {why}"
  | .ok ⟨plan,_⟩ => IO.println (repr ("qualified", plan.words.map (fun w => (w.1.pos,w.1.len))))
