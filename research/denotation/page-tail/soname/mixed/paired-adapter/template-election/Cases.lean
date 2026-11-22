import Patchelf.Elf.Adapter
import Patchelf.Elf.Parser
open Patchelf.Elf
private def dynamicRows (e : ElfFile) : List (List (DynTag × UInt64)) :=
  e.sections.toList.filterMap fun s => match s.content with
    | .dynamic xs => some (xs.toList.map fun r => (r.tag,r.value))
    | _ => none
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let raw ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse raw).mapError reprStr)).elf
  let t ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
  let some i := e.dynamicIdx | throw (IO.userError "DYNAMIC missing")
  let some old := e.sections[i]? | throw (IO.userError "DYNAMIC index")
  let synth := DynamicSection.empty t.dynstr
  let ctx : LayoutCtx := ⟨0,none,none,none,none⟩
  let vendor := DynTag.decode 0x61000001
  let rows : Array DynEntry := #[⟨vendor,72⟩,⟨.rela,4160⟩,⟨vendor,71⟩,⟨.null,99⟩]
  let second : Section := {old with content := .dynamic #[⟨.null,77⟩]}
  let tagged := e.updateSectionContent i (.dynamic rows)
  let absent : ElfFile := {e with sections := e.sections.filter (·.type != Layout.ShType.SHT_DYNAMIC)}
  let missingNull := e.updateSectionContent i (.dynamic #[⟨.rela,4160⟩])
  let duplicate : ElfFile := {missingNull with sections := missingNull.sections.push second}
  for (name,input) in [("absent",absent),("empty",e.updateSectionContent i (.dynamic #[])),
      ("distinct payload",tagged),("duplicate",duplicate),
      ("unterminated",missingNull)] do
    IO.println s!"{name} {repr input.dynamicIdx} existing={repr (dynamicRows input)} revised={repr (dynamicRows (Adapter.applyDynamic input (some synth)))}"
  IO.println s!"synthetic={repr ((synth.assembleEntries ctx).toList.map fun r => (r.tag,r.value))}"
