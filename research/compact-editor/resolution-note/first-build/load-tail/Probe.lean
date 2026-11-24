import TailRead
open Editor Header
private def loadWrites (name : String) : IO Writes := do
  let lines := (← IO.FS.readFile name).trimAscii.toString.splitOn "\n"
  return ← lines.mapM fun line => do
    let [p,raw] := line.splitOn " " | throw (IO.userError "write")
    let some offset := p.toNat? | throw (IO.userError "offset")
    let mut bytes := ByteArray.empty
    let mut cs := raw.toList
    while let a :: b :: rest := cs do
      bytes := bytes.push (16 * digit a + digit b).toUInt8
      cs := rest
    return (offset,bytes)
where digit (c : Char) : Nat := if c ≤ '9' then c.toNat-48 else c.toNat-87

private def poolBacking (src raw : ByteArray) (pos : Nat) (before after : Writes) :
    Option (PLift ((Area.mk pos raw.size).bytes (emit src (before++(pos,raw)::after)) = raw)) := do
  let ⟨room,clear⟩ ← FileReading.verified (pos+raw.size ≤ src.size ∧
    ∀ w ∈ after, pos+raw.size ≤ w.1 ∨ w.1+w.2.size ≤ pos)
  return ⟨by simpa only [emit,List.foldl_append] using
    TailRead.installed (emit src before) raw pos after (Nat.le_trans room (Fit.emit_grows src before)) clear⟩

def main (args : List String) : IO Unit := do
  for stem in args do
    let src ← IO.FS.readBinFile (stem++".so")
    let payload ← IO.FS.readBinFile (stem++"/payload")
    let [p,q] := (← IO.FS.readFile (stem++"/info")).trimAscii.toString.splitOn " " | throw (IO.userError "info")
    for (file,want) in [("writes",true),("exec-only",false),("clobber",false),("adjacent",true)] do
      let ws ← loadWrites (stem++"/"++file)
      let got := (TailRead.carrier src payload p.toNat! q.toNat! ws).isSome
      if got != want then throw (IO.userError (stem++"/"++file))
      IO.println s!"{stem} {file} qualified {got}"
    let bytes ← IO.FS.readBinFile (stem++"/new-pool")
    let before ← loadWrites (stem++"/before-pool")
    let after ← loadWrites (stem++"/after-pool")
    unless (poolBacking src bytes p.toNat! before after).isSome do throw (IO.userError "pool")
    IO.println s!"{stem} complete growing string-pool backing qualified"
