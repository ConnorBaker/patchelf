import CheckedGapInsertion
open ElfDenotation Growth DirectBoundary LocalRoles RoleCore InsertionContext NameOnly.RuntimeCore
def main (args : List String) : IO Unit := do
  for f in args do
    let b := Buffer.ofByteArray (← IO.FS.readBinFile f)
    let doc ← IO.ofExcept (readBoundary b)
    let w ← IO.ofExcept (WatchPolicy.jmprel.elect b doc)
    let e ← IO.ofExcept (mapExtent b doc.image.programs w.address w.size)
    let obs ← IO.ofExcept (InsertionContext.observe b doc w)
    unless extentBytes e == obs.watched do throw (IO.userError "mapping differs")
    let [s] := doc.image.sections.rows.filter (watchesSection w) | throw (IO.userError "section election")
    IO.println (repr (f,w.address,w.size,SectionVersions.field s .fileSize,obs.watched.size,obs.watched.data.toList))
