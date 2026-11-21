import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  for a in args do
    let src ← IO.FS.readBinFile a
    let res : Except String _ := do
      let v ← view src
      let dyn ← v.section src ".dynamic"
      let linked ← v.format.rows src dyn.file
      let some pages := v.i386Pages src | throw "missing page"
      let mapped ← (← v.i386ProgramRoles src pages).mapM (v.mappedDynamic src pages ·)
      let refs ← v.stringRoles src pathStringTag
      let values ← mapped.mapM fun (addr, rows) => do
        let origin ← v.runtimeOrigin (some pages) src addr ((rows.size+1)*v.format.dynamic.size)
        return (origin.pos,rows.size,rows[1]?,rows==linked)
      return (dyn.file.pos,linked.size,linked[1]?,values,refs.all (fun r => some r == refs.head?))
    IO.println s!"{a} {repr res}"
