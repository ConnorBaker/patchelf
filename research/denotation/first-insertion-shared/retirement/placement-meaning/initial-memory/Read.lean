import Editor.Header
open Editor.Header

def main (files : List String) : IO Unit := do
  let [left,right] := files | throw (IO.userError "expected original and compared file")
  let original ← IO.FS.readBinFile left
  let next ← IO.FS.readBinFile right
  let (_,a) ← IO.ofExcept (table original original true)
  let (_,b) ← IO.ofExcept (table next next true)
  IO.println (keepsInitial original next a b 4096 [⟨0x420800,1⟩])
