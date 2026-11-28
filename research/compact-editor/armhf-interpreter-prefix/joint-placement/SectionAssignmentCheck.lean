import SectionPublication

open SectionAssignment Editor.Header

def main (args : List String) : IO Unit := do
  let [src,dest,path,interp,budget,subscriber] := args | throw (IO.userError "expected FILE OUT RUNPATH INTERP ROOM AREA")
  let some room := budget.toNat? | throw (IO.userError "invalid original grant")
  let held ← if subscriber == "-" then pure [] else do
    let some pos := subscriber.toNat? | throw (IO.userError "invalid byte position")
    pure [Area.mk pos 1]
  let some out := derive? (← IO.FS.readBinFile src) path.toUTF8 interp.toUTF8 room held
    | throw (IO.userError "assignment refused")
  IO.FS.writeBinFile dest out.val
