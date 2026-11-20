import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedPathSet
def main (files : List String) : IO Unit := do
 for file in files do
   let src ← IO.FS.readBinFile file
   let observed : Except String (List (Nat × Nat) × Nat) := do
     let some s ← pathNameSource src | throw "unsupported"
     let (words,reads) ← spellingPlan src s "q".toUTF8 false
     return (words.map (fun (w : Span × ByteArray) => (w.1.pos,w.1.len)),reads.length)
   IO.println (repr (file,observed))
