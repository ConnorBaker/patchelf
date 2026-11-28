import HeaderRolesSource
open HeaderRoles Editor.Header

/-- Check the source witness from the original nominal interpreter backing. No
    construction, directory election on an output or successful edit is assumed. -/
def available (src name : ByteArray) : Bool := Id.run do
  let some t := prepare src (some name) (some true) | return false
  let some (p,n,_) := t.pointer | return false
  return t.ps.any fun l => l.kind == 1 && l.info &&& 4 != 0 &&
    l.file.covers ⟨p.file.pos,n.size+1⟩ && p.file.pos < l.file.stop &&
    (t.offer src p.file.pos (l.va + (p.file.pos-l.file.pos))).isSome

def main (args : List String) : IO UInt32 := do
  let [name,plain,unchanged,conflict] := args | return 2
  let hits ← [plain,unchanged,conflict].mapM fun file => do
    return available (← IO.FS.readBinFile (System.FilePath.mk file)) name.toUTF8
  IO.println (reprStr hits)
  return if hits == [true,true,false] then 0 else 1
