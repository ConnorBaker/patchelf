import EarlierSelected
open Patchelf.Elf Patchelf.Elf.NeededReplacement
def main (args : List String) : IO Unit := do
  let a := ("libchoice.so".toUTF8,"other.so".toUTF8)
  let b := (a.2,a.1)
  for f in args do
    let src ← IO.FS.readBinFile f
    for pairs in [[a,b],[a],[]] do
      let proof := match VersionWord.Joint.earlierRejected src pairs with
        | .ok ⟨all⟩ =>
          let _ := all 4096
          "proven for all pages"
        | .error e => e
      let run := match foreignReplace src pairs 4096 with
        | .ok dst => if dst == src then "returned original" else "returned changed bytes"
        | .error e => e
      IO.println (repr (f,pairs.length,proof,run))
