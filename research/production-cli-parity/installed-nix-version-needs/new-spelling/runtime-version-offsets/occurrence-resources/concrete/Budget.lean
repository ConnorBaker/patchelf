import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedPathSet
@[noinline] def trial (file : ByteArray) (s : PathNameSource) (text : ByteArray) :
    Except String (Nat × Nat × Nat) := do
  let (words,reads) ← spellingPlan file s text false
  return (words.length,(words.head?.map (fun w => w.1.pos)).getD 0,reads.length)
def main (files : List String) : IO Unit := do
 for file in files do
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError file)
  for text in ["q","k","w","u","n"] do
    let start ← IO.monoNanosNow
    let value := trial src s text.toUTF8
    let result := toString (repr value)
    let size := result.length
    let stop ← IO.monoNanosNow
    IO.println s!"{file}\t{text}\t{stop-start}\t{size}\t{result}"
