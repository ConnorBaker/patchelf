import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    let row := fun i => v.format.field bs v.format.program (v.phBase i)
    let i ← IO.ofExcept (uniqueIndex v.segments (·.kind == 0x60000099) "one watched byte")
    let observed ← IO.ofExcept (ClassView.interpreterWorldValues v bs fun ls _ => do
      let b ← v.runtimeBytes (some ls) bs (row i .address) (row i .memorySize)
      return b.toList)
    IO.println s!"{System.FilePath.fileName file} file={repr ((Span.mk (row i .offset) (row i .fileSize)).bytes bs).toList} mapped={repr observed}"
