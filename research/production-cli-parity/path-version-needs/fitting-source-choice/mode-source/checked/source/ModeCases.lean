import ModeOutcome
open Patchelf.Elf Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    for force in [false,true] do
      match checked { forceRpath := force } src "$ORIGIN/providers".toUTF8 pe.elf with
      | .error msg => IO.println (repr (name,force,msg))
      | .ok ⟨plan,_⟩ => IO.println (repr (name,force,"qualified",
          plan.words.map (fun w => (w.1.pos,w.1.len)),plan.reads.length))
