import Editor.Dynamic

open Editor Header Dynamic

/-- Compare fresh mapped DYNAMIC storage and the original terminal writer on one
    shared library with a resident string and space for one additional row. -/
def realizeTable (src : ByteArray) (tag index : Nat) (mode : String) : Except String ByteArray := do
  let (s,(pt,ps)) ← prefixSite src
  let old ← prefixWords src
  let dyn := s.entry
  let f := Header.format src
  let added := [(tag,index)]
  if mode == "terminal" then
    return ← insertPrefix src ps s.table.2 dyn old added none (old.length-1)
  let row := prefixBytes f added (dyn.file.bytes src)
  let some support := memorySupport src ps s.table.2 (some dyn) | throw "unsupported source readers"
  let spans := Header.fileReaders ps support.ranges ++ [dyn.file]
  let (pos,va,plan) ← freshPlace src row ps s.table.2 [⟨0,f.headerSize⟩,pt,s.table.1]
    support spans dyn.alignment none
  unless Header.preserves src spans plan do throw "fresh storage changes original observations"
  let staged := emit src plan
  let (_,after) ← Section.rows staged true
  let some ph := after.find? (·.kind == 2) | throw "missing PT_DYNAMIC"
  let some load := after.find? (fun p => p.kind == 1 && p.file.covers ⟨pos,row.size⟩)
    | throw "missing new LOAD"
  let flags := if mode == "read-only" then 4 else 6
  let pg := f.putWord ph.base
  let sh := f.putWord dyn.base
  let fields := [sh (f.rowOffset false) pos, sh (f.rowAddress false) va,
    sh (f.rowSize false) row.size, pg (f.rowOffset true) pos, pg (f.rowAddress true) va,
    pg f.physical va, pg (f.rowSize true) row.size, pg f.memorySize row.size,
    (ph.base+f.programFlags, f.encode flags 4), (load.base+f.programFlags, f.encode flags 4)]
  let out := emit staged fields
  unless dyn.file.bytes src == dyn.file.bytes out && (← prefixWords out) == added ++ old do
    throw "fresh or original physical reading changed"
  return out

def main (args : List String) : IO Unit := do
  let [input, output, tag, index, mode] := args | throw (IO.userError "input output tag index mode")
  let src ← IO.FS.readBinFile input
  let out ← IO.ofExcept (realizeTable src tag.toNat! index.toNat! mode)
  IO.FS.writeBinFile output out
