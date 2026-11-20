import Patchelf.CLI
open Patchelf.Elf ClassView
def viewSlot (v : MappedPathSet.VersionSlot src) :=
  (v.stop,v.span.pos,v.span.len,v.bytes.data,v.reads.map fun a => (a.pos,a.len),v.tags)
def main (args : List String) : IO Unit := do
  let text::paths := args | throw (IO.userError "text files...")
  for path in paths do
    let src ← IO.FS.readBinFile path
    let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
    let tv ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
    let some row := (e.dynamic.getD #[]).find? (·.isRpathish) | throw (IO.userError "no path")
    let some sec := e.dynstrIdx.bind (e.sections[·]?) | throw (IO.userError "missing pool section")
    let i := row.value.toNat
    let some old := tv.dynstr.toTable.lookup i | throw (IO.userError "source path")
    let slot := MappedPathSet.versionSlot src ⟨sec.offset.val,sec.encodedSize⟩ i old text.toUTF8
    let outer := exclusiveSlotAt? src e tv row none (some text.toUTF8)
    IO.println (reprStr (path,slot.map viewSlot,outer.map fun (bounds,sel) => (bounds,sel.map viewSlot)))
