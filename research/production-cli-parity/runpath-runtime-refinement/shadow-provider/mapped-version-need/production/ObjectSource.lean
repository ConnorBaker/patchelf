import Patchelf.Elf.NeededSpelling
open Patchelf.Elf ClassView NeededReplacement StoredNeeded
def main (pairs : List String) : IO Unit := do
  let args := pairs.toArray
  unless args.size%2 == 0 do throw (IO.userError "expected file/name pairs")
  for i in [:args.size/2] do
    let file := args[2*i]!
    let text := args[2*i+1]!
    let src ← IO.FS.readBinFile file
    let (v,writes,reads) ← IO.ofExcept <| spellingMaterials src "libchoice.so".toUTF8 text.toUTF8
    let objects ← IO.ofExcept <| declaredObjects v src
    IO.println s!"{file} {text}: object spans {(objects.map fun s => (s.pos,s.len))}; licensed {decide (Licensed src writes reads)}"
