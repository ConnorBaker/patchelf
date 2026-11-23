import Acquire
import Editor.Interpreter
open Editor Header
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  let src ← IO.FS.readBinFile file
  let t ← IO.ofExcept (tableSpec src true)
  let (_,rows) ← IO.ofExcept (Section.rows src true)
  for i in [:rows.size] do
    let some e := rows[i]? | continue
    if e.kind != 3 then continue
    let at_ := e.base+24
    let rawValue := src.extract at_ (at_+8)
    let p := (rawValue[0]!).toNat+1
    for (name,ws) in [("equal-kind",[(e.base,src.extract e.base (e.base+4))]),("unread-PA",[(at_,le p)])] do
      let out := emit src ws
      let some changed := (← IO.ofExcept (Section.rows out true)).2[i]? | continue
      let same := e.base == changed.base && e.file.pos == changed.file.pos && e.file.len == changed.file.len && e.kind == changed.kind && e.va == changed.va
      IO.println s!"{name} retained={same} accepted={(Source.checkedRow true src ws t true i e).isOk}"
