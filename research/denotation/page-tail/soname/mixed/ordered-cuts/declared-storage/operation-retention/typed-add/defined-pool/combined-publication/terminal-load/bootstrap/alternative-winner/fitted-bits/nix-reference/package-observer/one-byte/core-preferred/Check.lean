import Agreement

def main (args : List String) : IO Unit := do
  let [src, key, pos, mask, dest] := args | throw (IO.userError "expected template key position mask output")
  let file ← IO.FS.readBinFile src
  let i := pos.toNat!
  if hi : i < file.size then
    let i : Fin file.size := ⟨i,hi⟩
    let old := file[i]
    let mask := mask.toNat!.toUInt8
    let chosen := CoreInfix.preferred file key.toUTF8 i old mask
    unless chosen == SourceWindow.preferred file key.toUTF8 i old mask do
      throw (IO.userError "preferred choices differ")
    if let some b := chosen then IO.FS.writeBinFile dest (file.set i b)
    IO.println s!"{chosen} / ascending {CoreInfix.choose file key.toUTF8 i old mask}"
  else throw (IO.userError "site out of bounds")
