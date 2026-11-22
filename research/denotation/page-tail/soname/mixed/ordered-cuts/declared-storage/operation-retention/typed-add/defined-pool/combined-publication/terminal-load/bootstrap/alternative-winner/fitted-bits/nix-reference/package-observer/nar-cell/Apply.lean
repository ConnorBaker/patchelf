import NarCell

def main (args : List String) : IO Unit := do
  let [path,pos,key,eligible] := args | throw (IO.userError "NAR offset key eligibility")
  let nar ← IO.FS.readBinFile path
  let i := pos.toNat!
  if h : i < nar.size then
    let b := NarCell.select (eligible == "yes") nar.data key.toUTF8.data ⟨i,h⟩ nar[i] 8
    IO.println (b.map (fun x => toString x.toNat) |>.getD "none")
  else throw (IO.userError "offset outside archive")
