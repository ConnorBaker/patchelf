import Patchelf.Elf.ClassPlacement
open Patchelf.Elf
def main (paths : List String) : IO Unit := do
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let result : Except String (List (Nat × Nat × Option Nat) × Array (Nat × Array Nat)) := do
      let v ← ClassView.view bytes
      let some layers := v.i386Pages bytes | throw "expected i386"
      let origins ← v.i386ProgramOrigins bytes layers
      let active ← origins.mapM fun origin => do
        let (addr,rows) ← v.mappedDynamic bytes layers origin
        let rel := rows.find? (fun row => row.1 == 17)
        pure (origin,addr,rel.map Prod.snd)
      let (_, recorded) ← ClassView.observeRelocationSites bytes (fun _ addr _ sites =>
        (addr,sites.map (fun site => ClassView.InitialWord.read site bytes)))
      return (active,recorded)
    IO.println s!"{System.FilePath.fileName path} {repr result}"
