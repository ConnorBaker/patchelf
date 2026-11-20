import CheckedGapInsertion
open ElfDenotation Growth DirectBoundary LocalRoles RoleCore InsertionContext NameOnly.RuntimeCore

def main (args : List String) : IO Unit := do
  for f in args do
    let b := Buffer.ofByteArray (← IO.FS.readBinFile f)
    let answer := do
      let doc ← readBoundary b
      let w ← WatchPolicy.jmprel.elect b doc
      let part := (InsertionContext.observe b doc w).map fun (o : InsertionContext.Observation) => o.watched.size
      let mapped ← mapExtent b doc.image.programs w.address w.size
      return (w.address,w.size,(extentBytes mapped).size,part)
    IO.println (repr (f,answer))
