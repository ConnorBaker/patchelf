import Editor.ResolutionNote
open Editor Header ResolutionNote

def main (args : List String) : IO Unit := do
  let expected ← IO.FS.readBinFile args.head!
  for path in args.tail do
    let b ← IO.FS.readBinFile path
    let v ← IO.ofExcept (inspect b)
    let s ← IO.ofExcept (Section.namedEntry b sectionName)
    let (_,ps) ← IO.ofExcept (Section.rows b true)
    let some p := ps.find? (·.kind == 4) | throw (IO.userError "missing PT_NOTE")
    let mapped ← IO.ofExcept (mappedNotes b ps p)
    let some (some name) := v.named | throw (IO.userError "missing named descriptor")
    unless name == expected do throw (IO.userError "changed named descriptor")
    IO.println s!"{p.alignment} {name.size} {mapped.all (· == s.file.bytes b)} {v.runtime.length} {v.runtime == [name]}"
