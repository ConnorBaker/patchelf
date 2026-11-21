import LivePublication
open Patchelf.Elf ClassView StoredNeeded CacheFitImage.TwoMode
def main (args : List String) : IO Unit := do
  let [file, into, m] := args | throw (IO.userError "source, result directory, mode")
  let force := m == "force"
  let src ← IO.FS.readBinFile file
  for (tag,text) in [("prefix","$O"),("dollar","$"),("dot",".")] do
    let dest := into ++ "/" ++ m ++ "-" ++ tag
    let ⟨ws,_⟩ ← IO.ofExcept (PlainVersions.admitted force src text dest file)
    let predicted := emit src ws
    let out ← IO.ofExcept (originalSet force src text dest file)
    if predicted != out.val then throw (IO.userError "independent interpretation differed")
    IO.FS.writeBinFile dest predicted
    IO.println s!"{m} {text}: source and literal public result agree; bytes={predicted.size}"
