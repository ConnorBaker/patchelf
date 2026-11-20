import TraceAcquire
open Patchelf.Elf Patchelf.Elf.ClassView FixedOrigin.GrowingNames
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let run : Except String Bool := do
      let v ← view src
      let rd := {actual v v.format src with counts := fun _ _ => .error "interrupted count acquisition"}
      let old := core v v.format src.size rd
      let fresh := SymbolTrace.trace v v.format src.size rd
      let .error "interrupted count acquisition" := old | throw "old diagnostic"
      let .error "interrupted count acquisition" := fresh | throw "new diagnostic"
      return true
    IO.println s!"{file}: {repr run}"
