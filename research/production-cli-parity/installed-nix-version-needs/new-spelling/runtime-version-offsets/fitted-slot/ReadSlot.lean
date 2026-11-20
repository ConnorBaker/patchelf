import Patchelf.CLI.Flags
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for i in [:args.length / 2] do
    let some file := args[2*i]? | throw (IO.userError "file")
    let some text := args[2*i+1]? | throw (IO.userError "text")
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let e := pe.elf
    let v ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
    let some path := (e.dynamic.getD #[]).find? (·.isRpathish) | throw (IO.userError "path")
    let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "roles")
    let (pool,span)::_ ← IO.ofExcept (MappedPathSet.pools src source) | throw (IO.userError "pools")
    let i := path.value.toNat
    let some old := (StringTable.mk pool.pool).lookup i | throw (IO.userError "old")
    let (_,spans) ← IO.ofExcept (MappedPathSet.versionResources src source)
    let raw := text.toUTF8
    let selected := exclusivePathAt? src e v path none (some raw)
    let slot := MappedPathSet.versionSlot src span i old raw
    let overlapping := spans.filter (·.overlaps ⟨span.pos+i,old.size+1⟩)
    IO.println (repr (file,text,selected,(slot.map (fun s => (s.stop,s.tags))),(overlapping.map (fun r => (r.pos-(span.pos+i),r.len))).eraseDups))
