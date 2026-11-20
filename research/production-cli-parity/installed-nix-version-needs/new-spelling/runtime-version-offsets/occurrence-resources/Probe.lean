import DropFast
import Patchelf.CLI
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let text :: files := args | throw (IO.userError "text files...")
  for file in files do
    let src ← IO.FS.readBinFile file
    let p ← IO.ofExcept ((parse src).mapError reprStr)
    let e := p.elf
    let v ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
    let some path := (e.dynamic.getD #[]).find? (·.isRpathish) | throw (IO.userError "no path")
    let defs : Option (SourceDefinitions src) := match h : readVersionDefinitions src with
      | .ok d => some ⟨d,h⟩ | .error _ => none
    let before := exclusivePathAt? src e v path defs (some text.toUTF8)
    let after := allRolesAt? src e v path defs (some text.toUTF8)
    let x := do
      let some i := e.dynstrIdx | throw "pool"
      let some sec := e.sections[i]? | throw "section"
      let start := path.value.toNat
      let some old := v.dynstr.toTable.lookup start | throw "old path"
      return ← MappedPathSet.versionSlot src ⟨sec.offset.val,sec.encodedSize⟩ start old text.toUTF8
    IO.println (repr (file,defs.isSome,before,after,x))
