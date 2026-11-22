import Agreement
open FileByte
def main (args : List String) : IO UInt32 := do
  let [mode,path,text,index,m] := args | return 2
  let file ← IO.FS.readBinFile path
  let key := text.toUTF8
  let p := index.toNat!
  let mask := m.toNat!.toUInt8
  if h : p < file.size then
    let i : Fin file.size := ⟨p,h⟩
    let start ← IO.monoNanosNow
    let b := match mode with
      | "math" => DirectMathlib.pick file key i file[i] mask
      | "direct" => direct file.data key.data i file[i] mask
      | _ => solve file.data key.data i file[i] mask
    IO.println s!"{b} {((← IO.monoNanosNow)-start)}"
    return 0
  else return 2
