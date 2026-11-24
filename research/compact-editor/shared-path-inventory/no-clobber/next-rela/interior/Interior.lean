import Editor.StringPool

open Editor.StringPool

def internAfter (pool interior name : ByteArray) (index : Nat) (clean : 0 ∉ name.data) :
    Choice pool name :=
  let c := internAt (pool ++ interior) index name clean
  have grows : ∃ rest, c.bytes = pool ++ rest := by
    obtain ⟨tail, h⟩ := c.grows
    exact ⟨interior ++ tail, by rw [h, ByteArray.append_assoc]⟩
  ⟨c.bytes, c.index, grows, c.reads⟩

def main (args : List String) : IO Unit := do
  let [file,requested] := args | throw (IO.userError "expected file and pathname")
  let src ← IO.FS.readBinFile file
  let old := src.extract 0x2f0 0x357
  let raw := src.extract 0x357 0x418
  let name := requested.toUTF8
  if h : 0 ∉ name.data then
    let plain := internAt old 89 name h
    let kept := internAfter old raw name 89 h
    IO.println s!"original {plain.index}; retained interior {kept.index}; size {kept.bytes.size}"
  else throw (IO.userError "embedded NUL")
