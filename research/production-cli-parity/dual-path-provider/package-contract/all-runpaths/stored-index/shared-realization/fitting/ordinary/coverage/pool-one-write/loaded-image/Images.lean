import SingleSource
import IndexInput
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing rows")
    let raw := "$ORIGIN/../lib".toUTF8
    let (area,va,ws,_) ← IO.ofExcept (Single.placement src s raw true)
    let out ← IO.ofExcept (Single.moveRawPool src s raw true)
    IO.FS.writeBinFile (file++".raw") out
    let clean ← IO.ofExcept (cleanup src s out (moved := true))
    IO.FS.writeBinFile (file++".clean") clean
    let decl ← IO.ofExcept (pathObjects src s)
    let some (_,rs) := s.worlds.find? (fun r => r.1==4096) | throw (IO.userError "missing world")
    let some role := rs[0]? | throw (IO.userError "missing role")
    let dyn ← IO.ofExcept (runtimeObjects src s role)
    let mut log := s!"pool {area.pos} {area.len} {va}\n"
    let v := s.view
    unless PoolIndex.window src ws v.ehdr == v.ehdr.bytes src do throw (IO.userError "changed projected ELF header")
    let pht := PoolIndex.window src ws v.pht
    for i in [:v.segments.size] do
      let ph := v.format.field pht v.format.program (i*v.format.program.size)
      log := log ++ s!"program {ph .kind} {ph .flags} {ph .offset} {ph .address} {ph .fileSize} {ph .memorySize}\n"
    for (w,b) in ws do log := log ++ s!"word {w.pos} {b.size}\n"
    for (which,os) in [("decl",decl),("mapped",dyn)] do
      for o in os do
        log := log ++ s!"{which} {o.table} {o.symbol} {o.memory.pos} {o.memory.len}\n"
    IO.FS.writeFile (file++".geometry") log
    let checked := match check src s raw true out with
      | .ok _ => "accepted" | .error why => why
    let retained := (← IO.ofExcept (initialObjects src)) == (← IO.ofExcept (initialObjects out))
    IO.println s!"{file} retainedObjects={retained} fullCheck={checked}"
