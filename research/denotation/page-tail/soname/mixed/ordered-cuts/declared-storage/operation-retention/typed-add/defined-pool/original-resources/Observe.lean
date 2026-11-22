import VersionExit
open Patchelf Elf ClassView MappedPathSet CLI DefinedPool
def main (args : List String) : IO Unit := do
  for arg in args do
    let b ← IO.FS.readBinFile (arg++"/src")
    let e := (← IO.ofExcept ((parse b).mapError parseErrorMessage)).elf
    let c ← IO.ofExcept (qualify b "$ORIGIN/../lib".toUTF8 e)
    let q := c.original
    let out ← IO.FS.readBinFile (arg++"/candidate")
    let some rs ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing output")
    let a ← IO.ofExcept (rs.view.definitionArea out)
    let obs ← IO.ofExcept (definedPoolReads out rs)
    let old := q.area.strings.bytes b
    let dest := a.strings.bytes out
    let windows := q.names.all fun (k,v) =>
      old.extract k (k+v.size+1) == dest.extract k (k+v.size+1)
    let planned := (c.planned.table.pos,c.planned.strings.pos,c.planned.strings.len)
    let observed := (a.table.pos,a.strings.pos,a.strings.len)
    let agree := planned==observed && obs.1.names==q.names && a.table.bytes out==q.area.table.bytes b &&
      a.count==q.area.count && windows && obs.2.length==q.names.size+1
    IO.println s!"{arg} source=true extraTags={(extraTags q.roles).eraseDups} occurrences={(extraTags q.roles).length} worlds={q.roles.worlds.map (fun w => (w.1,w.2.length))} VERDEF={q.area.count} Verdaux={q.names.size} oldPos={q.area.strings.pos} oldLen={old.size} layout={planned} emitted={observed} prefixChanged={old != dest.extract 0 old.size} windows={windows} agree={agree}"
    unless agree do throw (IO.userError "source/target discriminator")
