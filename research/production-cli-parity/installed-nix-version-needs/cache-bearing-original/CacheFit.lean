import ModeOutcome
open Patchelf.Elf Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  let [name,request,dest] := args | throw <| IO.userError "expected input, raw request and output prefix"
  let raw ← IO.FS.readBinFile request
  do
    let src ← IO.FS.readBinFile name
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    for force in [false,true] do
      match checked { forceRpath := force } src raw pe.elf with
      | .error msg => IO.println (repr (name,force,msg))
      | .ok ⟨plan,_⟩ =>
        IO.FS.writeBinFile (dest ++ (if force then "True" else "False")) (StoredNeeded.emit src plan.words)
        IO.println (repr (name,force,"qualified",
          plan.words.map (fun w => (w.1.pos,w.1.len)),plan.reads.length))
