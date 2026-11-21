import OrdinaryCacheSource
open Patchelf Elf ClassView StoredNeeded CacheRemoval CLI
 def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  let result := do
    let v ← view src
    let dyn ← v.section src ".dynamic"
    let i ← uniqueIndex v.sections (fun s => s.file==dyn.file && s.kind==6) "DYNAMIC owner"
    let p ← cacheErasure src
    let d ← planNeededRemoval src MipsRemoval.libs false
    let cell := v.format.sectionTable.locate .name (v.sht.pos+i*v.format.sectionTable.size)
    let ws := (cell,zeroBytes cell.len)::(p.val.words++d.words)
    let out := emit src ws
    let named := do (← view out).dynamicStrings out
    let roles := publishedMipsRoles MipsRemoval.args (MipsRemoval.opts false) src out MipsRemoval.action
    let licensedReader := linkedRemoval src ws v.format MipsRemoval.libs
    pure (cell, named.isOk,roles.isOk,licensedReader.isOk)
  IO.println (reprStr result)
