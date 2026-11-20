import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let result := originalCommand src "$ORIGIN/providers" "/tmp/unused-mode-domain-output" file
    match result with
    | .error why => IO.println (repr (file,false,why))
    | .ok ⟨f,_⟩ => IO.println (repr (file,true,toString f.plan.words.length))
