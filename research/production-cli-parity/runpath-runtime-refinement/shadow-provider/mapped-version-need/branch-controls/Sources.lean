import Patchelf.Elf.NeededReplacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8)]
    let analyze : Except String _ := do
      let v ← view src
      let some layers := v.i386Pages src | throw "not Linux i386"
      let origins ← v.i386ProgramRoles src layers
      let ((),cache) ← (noRuntimeCache src.size).run src
      let (((f,sites),_),support) ← (requirements src.size).run src
      let asgn ← assign src pairs f sites
      let ws := writes sites asgn.val
      return (origins,cache.length,support.length,decide (Licensed src ws (cache++support)),
        ws.map fun (s,bytes) => (s.pos,s.len,index f (s.bytes src),index f bytes))
    IO.println (repr ((System.FilePath.mk file).fileName,analyze))
