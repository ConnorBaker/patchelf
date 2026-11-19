import DirectBoundary
open ElfDenotation Growth NameOnly.RuntimeCore SectionVersions
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let bytes := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let run : Except String String := do
    let (order,h) ← runtimeHeader bytes
    let rows ← readSections bytes order h
    let (dyn,pool) ← AssociatedDynamic.resolve bytes rows
    return s!"DYNAMIC {dyn.index}, link {field dyn.row .link}, pool {pool.index}, offset {field pool.row .offset}, size {field pool.row .fileSize}"
  IO.println (repr run)
  match DirectBoundary.readBoundary bytes with
  | .ok _ => IO.println "Boundary accepted"
  | .error e => IO.println s!"Boundary rejected: {e}"
