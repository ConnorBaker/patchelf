import Filtered
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [src,req,dest] := args | throw (IO.userError "input request output")
  let src ← IO.FS.readBinFile src
  let text ← IO.FS.readBinFile req
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let start ← IO.monoMsNow
  let (ws,rs) ← IO.ofExcept (PoolReview.plan PoolReview.narrowObjects src s text false)
  let ws := ws.eraseDups
  let stop ← IO.monoMsNow
  IO.println s!"original resource plan words={(ws.map Prod.fst |>.map fun s => (s.pos,s.len)).eraseDups} reads={rs.length} ms={stop-start}"
  unless localLicense src ws rs do throw (IO.userError "original source writes conflict")
  let middle := StoredNeeded.emit src ws
  let some fresh ← IO.ofExcept (pathNameSource middle) | throw (IO.userError "missing rewritten roles")
  let out ← IO.ofExcept (stored middle fresh 29 text)
  let _ ← IO.ofExcept (Patchelf.CLI.PathOccurrences.check src s text false out)
  IO.FS.writeBinFile dest out
  IO.println s!"stored result equals middle={out == middle}"
  IO.println s!"original licensed write, stored, full actual PathOccurrences.check success size={out.size}"
