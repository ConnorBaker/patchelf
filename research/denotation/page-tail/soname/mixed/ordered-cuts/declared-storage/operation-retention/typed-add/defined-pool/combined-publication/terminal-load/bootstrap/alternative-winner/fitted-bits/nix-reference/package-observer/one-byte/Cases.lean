import Windows
open FileByte
def main (args : List String) : IO UInt32 := do
  let [path,keyText,position,maskText,destination] := args | return 2
  let file ← IO.FS.readBinFile path
  let key := keyText.toUTF8.data
  let p := position.toNat!
  let m := maskText.toNat!.toUInt8
  if h : p < file.size then
    let i := (⟨p,h⟩ : Fin file.size)
    let x := solve file.data key i file[i] m
    let y := direct file.data key i file[i] m
    IO.println s!"{file.size} {p} {m} {restrictions file.data key i} {x} {y}"
    if let some b := x then IO.FS.writeBinFile destination (file.set p b)
    return if x == y then 0 else 1
  else return 2
