import CoreInfix

def main (args : List String) : IO Unit := do
  let [path, text, offset, mask] := args | throw (IO.userError "file key offset mask")
  let file ← IO.FS.readBinFile path
  let i := offset.toNat!
  if h : i < file.size then
    let start ← IO.monoNanosNow
    let result := CoreInfix.choose file text.toUTF8 ⟨i,h⟩ file[i] mask.toNat!.toUInt8
    IO.println (repr result)
    IO.println ((← IO.monoNanosNow) - start)
  else throw (IO.userError "offset outside file")
