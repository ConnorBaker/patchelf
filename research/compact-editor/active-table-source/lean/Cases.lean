import ActiveTable
open Editor Header ActiveTable

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let (file,ps) ← IO.ofExcept (table src (src.extract 0 64) true)
    let some header := ps.find? (·.kind == 1) | throw (IO.userError "missing header LOAD")
    let old := claimed ps header.va file.pos
    let candidate := proposed ps header.va file
    let result := fun va => (check ps file va).toBool
    IO.println s!"{file.pos} {file.len} {old} {linux ps file.pos} {candidate} {result old} {result candidate}"
