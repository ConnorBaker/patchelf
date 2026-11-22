import SourceFile
open Patchelf Elf ClassView CLI EnrolledFile
def main (args' : List String) : IO Unit := do
  let [file,dest] := args' | throw (IO.userError "SOURCE DEST")
  let b ← IO.FS.readBinFile file
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let ids := [(25,47),(25,50)]
  let q ← IO.ofExcept (fromOriginal b pairs ids dest 200 456)
  let a := args pairs dest #[file]
  let opts : Options := {outputPath:=some ⟨dest⟩}
  flagFile a opts ⟨file⟩ [] ids
  let got ← IO.FS.readBinFile dest
  unless got == q.out do throw (IO.userError "published bytes differ")
  IO.println s!"certified and published {got.size} bytes"
