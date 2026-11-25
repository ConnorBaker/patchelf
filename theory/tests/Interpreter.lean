import ElfTheory.Interpreter

open ElfTheory Interpreter Coordinates

/-- Exercise the file entry while enrolling a second reader at an original file coordinate. -/
def main (args : List String) : IO Unit := do
  let [input,output,old,next,address] := args | throw (IO.userError "expected input output old new subscriber")
  let b ← IO.FS.readBinFile input
  let src := b.data.toVector
  let oldPath := old.toUTF8.data.toList
  let path := next.toUTF8.data.toList
  let some i := address.toNat? | throw (IO.userError "invalid subscriber position")
  if h : i < b.data.size then
    let c : Fin b.data.size := ⟨i,h⟩
    let keep : Request (Fin b.data.size) UInt8 := [(.inl c,src.get c)]
    -- Changing a low e_phoff byte would move the directory which elected the payload.
    let pos := if b[4]! = 2 then 32 else 28
    if hh : pos < b.data.size then
      let phoff : Fin b.data.size := ⟨pos,hh⟩
      let change : Request (Fin b.data.size) UInt8 := [(.inl phoff,src.get phoff ^^^ 1)]
      let retain : Request (Fin b.data.size) UInt8 := [(.inl phoff,src.get phoff)]
      unless (edit? src path change).isNone && (edit? src path retain).isSome do
        throw (IO.userError "changed/retained e_phoff alias did not discriminate")
    else throw (IO.userError "ELF header truncated")
    unless readFile src == some oldPath do throw (IO.userError "original kernel pathname differs")
    let some out := edit? src path keep | throw (IO.userError "incompatible requested pathname")
    unless readFile out == some path && out.get c == src.get c do throw (IO.userError "result readback differs")
    IO.FS.writeBinFile output ⟨out.toArray⟩
  else throw (IO.userError "subscriber beyond EOF")
