import ModePublication
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [path,dest,mode] := args | throw (IO.userError "SOURCE RESULT")
  let source ← IO.FS.readBinFile path
  let pe ← IO.ofExcept ((parse source).mapError reprStr)
  let e := pe.elf
  let some dyn := e.dynamic | throw (IO.userError "missing DYNAMIC")
  let some i := finalTagIndex dyn .runpath | throw (IO.userError "missing RUNPATH")
  let some r := dyn[i]? | throw (IO.userError "missing selected row")
  let some pool := e.dynstr | throw (IO.userError "missing pool")
  let some area := e.dynstrIdx.bind (e.sections[·]?) | throw (IO.userError "missing linked pool span")
  let some old := pool.lookup r.value.toNat | throw (IO.userError "malformed old spelling")
  let slot ← IO.ofExcept (versionSlotFrom source ⟨area.offset.val,area.encodedSize⟩ r.value.toNat old "$ORIGIN/providers".toUTF8)
  let out ← IO.ofExcept (slot.val.convert (if mode == "rpath" then 15 else 29))
  IO.FS.writeBinFile dest out
