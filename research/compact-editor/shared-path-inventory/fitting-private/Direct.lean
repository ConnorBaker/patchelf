import Editor.Dynamic

open Editor

/-- Candidate on a single named RUNPATH. Caller checks other readers separately. -/
def direct (src name : ByteArray) : Except String ByteArray := do
  let dyn ← Section.namedEntry src ".dynamic".toUTF8
  let pool ← Section.namedEntry src ".dynstr".toUTF8
  let rows ← Dynamic.wordsIn (Header.format src) (dyn.file.bytes src)
  let [(_,index)] := rows.filter (fun (t,_) => t == 15 || t == 29) | throw "path multiplicity"
  unless rows.contains (29,index) do throw "expected RUNPATH"
  let old ← StringPool.lookup (pool.file.bytes src) index
  unless name.size ≤ old.size && !(name.data.contains 0) do throw "request does not fit"
  return Header.emit src [(pool.file.pos + index, StringPool.fillPath old name)]

def main (args : List String) : IO Unit := do
  let [file,path,out] := args | throw <| IO.userError "expected INPUT PATH OUTPUT"
  IO.FS.writeBinFile out (← IO.ofExcept (direct (← IO.FS.readBinFile file) path.toUTF8))
