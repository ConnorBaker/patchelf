import Editor.Dynamic
open Editor Header Dynamic

/-- Product-selected row insertion followed by reusing freshPlace for the section contents.
    The resource control only admits an insertion that changed the source table in place. -/
def candidate (src path : ByteArray) (mode : String) : Except String ByteArray := do
  let (site,(pt,ps)) ← prefixSite src none true
  let q := site.entry
  let out ← insertName src 29 path none
  let body := q.file.bytes out
  unless emit src [(q.file.pos,body)] == out do throw "edit also changes storage outside the original DYNAMIC"
  let f := Header.format src
  let ss := site.table.2
  let some support := memorySupport src ps ss (some q) | throw "uninspected readers"
  let spans := Header.fileReaders ps support.ranges ++ [q.file]
  let (pos,va,writes) ← freshPlace src body ps ss [⟨0,f.headerSize⟩,pt,site.table.1] support spans q.alignment none
  unless Header.preserves src spans writes do throw "placement changes original readings"
  let staged := emit src writes
  let (_,after) ← Section.rows staged true
  let put := f.putWord q.base
  let mut fields := [put (f.rowOffset false) pos,put (f.rowAddress false) va]
  if mode == "joint" then
    if let some ph := after.find? (·.kind == 2) then
      let field := f.putWord ph.base
      fields := fields ++ [field (f.rowOffset true) pos,field (f.rowAddress true) va,
        field f.physical va,(ph.base+f.programFlags,f.encode 4 4)]
  let result := emit staged fields
  unless q.file.bytes result == q.file.bytes src do throw "changed original DYNAMIC"
  if mode == "joint" then
    unless (← read result) == (← read out) do throw "new active names differ"
  return result

def main (args : List String) : IO Unit := do
  let [mode,src,dest,path] := args | throw <| IO.userError "mode src dest path"
  IO.FS.writeBinFile dest (← IO.ofExcept (candidate (← IO.FS.readBinFile src) path.toUTF8 mode))
