import FileByte
open FileByte
def main (args : List String) : IO UInt32 := do
  let [mode,file,k,position,keep] := args | return 2
  let f := (← IO.FS.readBinFile file).data
  let key := k.toUTF8.data
  let p := position.toNat!
  let m := keep.toNat!.toUInt8
  if h : p < f.size then
    let i := (⟨p,h⟩ : Fin f.size)
    let start ← IO.monoNanosNow
    IO.println (if mode=="solve" then solve f key i f[i] m else direct f key i f[i] m)
    let stop ← IO.monoNanosNow
    IO.println (stop-start)
    return 0
  else return 2
