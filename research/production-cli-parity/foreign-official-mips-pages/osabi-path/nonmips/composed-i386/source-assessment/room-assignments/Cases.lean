import AllocationPrefix
open Patchelf Elf ClassView StoredNeeded Patchelf.Research Growth PoolAppend
def probe (src text : ByteArray) (page : Nat) := do
  let o ← original src text
  let p ← o.prefix page
  let (d,b) ← makeRoom o.v src src o.area (max 1 page)
  let mut out ← writeMove o.v src b o.move none
  for k in [Slot.fileSize,.memorySize] do
    out ← o.v.format.put out o.v.format.program (o.v.phBase o.load) k o.loadSize
  need (d==p.d && out==emit src (o.words d) && o.dyn.file.bytes out==o.dyn.file.bytes src) "actual field prefix differs"
  return (o.load,o.area.pos,o.move.file.len,o.dyn.file.pos,o.dyn.file.len,d,(o.words d).length,out.size)
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "input required")
  let src ← IO.FS.readBinFile path
  for page in [4096,8192,33554432] do
    IO.println (page,repr (probe src "$ORIGIN/libs".toUTF8 page))
