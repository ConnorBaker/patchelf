import Projection
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [file, req] := args | throw (IO.userError "source request")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile req
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let (vs,extra) ← IO.ofExcept (versionResources src s)
  let pools ← IO.ofExcept (pools src s)
  for (r,p) in (pools.head?.toList ++ pools.getLast?.toList) do
    let ns := vs ++ roleNames s r false
    let t ← IO.monoMsNow
    let slot := PoolReview.slot r.pool text ns (relativeReads p extra)
    IO.println s!"pool={r.pool.size} retained={ns.length} slot={slot} textLen={text.size}"
    IO.println s!"measuredMs={(← IO.monoMsNow)-t}"
