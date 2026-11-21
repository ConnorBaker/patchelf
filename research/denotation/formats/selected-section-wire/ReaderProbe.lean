import Patchelf.Elf.ClassView
import Patchelf.Elf.Schemas
open Patchelf.Elf Patchelf.Elf.ClassView

def main (files : List String) : IO Unit := do
  for file in files do
    let bs ← IO.FS.readBinFile file
    match view bs >>= (·.printedNeeded bs) with
    | .error msg => IO.println s!"{file} ERROR {msg}"
    | .ok names => IO.println s!"{file} OK {repr (names.map (·.map String.fromUTF8?))}"
  for wide in [false,true] do
    for msb in [false,true] do
      let f := Format.mk wide msb
      let bytes : ByteArray := ⟨#[0xaa,0xbb]⟩
      IO.println s!"partial {wide} {msb}: {f.field bytes f.sectionTable 0 .name} {repr (f.put bytes f.sectionTable 0 .name 1)}"
  IO.println s!"typed truncated name={(Decode.decodeShdr ⟨#[0xaa,0xbb]⟩ 0).name} flags={(Decode.decodeShdr ⟨#[0xaa,0xbb]⟩ 0).flags}"
