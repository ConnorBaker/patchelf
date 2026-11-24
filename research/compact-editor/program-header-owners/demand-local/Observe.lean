import Editor.Interpreter
open Editor Header

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply the GNU executable")
  let b ← IO.FS.readBinFile path
  let .ok (_,ps) := Section.rows b true | throw (IO.userError "missing program table")
  let rx := ps.find? (fun p => p.kind == 1 && p.file.pos == 0)
  let rw := ps.find? (fun p => p.kind == 1 && p.info == 6)
  let (some x,some y) := (rx,rw) | throw (IO.userError "missing R-X and RW- LOADs")
  let page := y.alignment
  let va := y.va/page*page
  let file := y.file.pos/page*page
  let other := x.va+file
  for atVA in [other,va] do
    let ranges := (fileReaders ps [⟨atVA,1⟩]).map fun a => (a.pos,a.len)
    IO.println (atVA,ranges,filePagesWith ps page (· == 5) file atVA 1,
      filePagesWith ps page (· == 6) file atVA 1)
  unless compatible ps page && other != va &&
    fileReaders ps [⟨other,1⟩] == fileReaders ps [⟨va,1⟩] &&
    filePagesWith ps page (· == 5) file other 1 && !filePagesWith ps page (· == 6) file other 1 &&
    filePagesWith ps page (· == 6) file va 1 && !filePagesWith ps page (· == 5) file va 1 do
    throw (IO.userError "the file projection does not witness the permission split")
