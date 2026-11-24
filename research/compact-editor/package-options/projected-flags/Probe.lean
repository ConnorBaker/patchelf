import Editor.DynamicPrefixProof
open Editor Header Dynamic Fit

private def table (src : ByteArray) : Except String (Format × ByteArray) := do
  return (format src,(← Section.site src ".dynamic".toUTF8).entry.file.bytes src)

private def predict (src : ByteArray) : Except String (List WordRow × List WordRow × List WordRow × List WordRow) := do
  let (f,b) ← table src
  let old ← wordsIn f b
  let some i := old.findIdx? (·.1 == flags1) | throw "absent"
  let atWord := (2*i+1)*f.width
  let raw := f.encode (old[i]!.2 ||| nodeflib) f.width
  let proposed := [(atWord, raw)]
  let undo := [(atWord, b.extract atWord (atWord+f.width))]
  let ordinals := List.range (b.size/(2*f.width))
  let read (writes : Writes) := ordinals.mapM fun j =>
    match forecast b writes (row f j) with
    | some value => value
    | none => throw "row exceeds original area"
  let changed ← read proposed
  let restored ← read (proposed ++ undo)
  let before ← ordinals.mapM (cellAt f b)
  unless changed == before.modify i (fun r => (r.1,r.2 ||| nodeflib)) && restored == before do throw "wrong proposal"
  return (old,changed.take old.length,restored.take old.length,changed)

def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "expected original and output")
  let (a,b,c,allRows) ← IO.ofExcept (predict (← IO.FS.readBinFile src))
  let bytes ← IO.FS.readBinFile out
  let got ← IO.ofExcept (prefixWords bytes)
  let (f,body) ← IO.ofExcept (table bytes)
  let full ← IO.ofExcept ((List.range (body.size/(2*f.width))).mapM (cellAt f body))
  unless got == b && full == allRows do throw (IO.userError "published rows differ from prediction")
  let values (xs : List WordRow) := (xs.filter (·.1 == flags1)).map Prod.snd
  IO.println s!"stopped {a.length}/{allRows.length}; original {values a}; projected {values b}; reversed {values c}"
