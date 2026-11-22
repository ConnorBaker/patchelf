import FamilyInput
open Patchelf Elf Encoder ClassView MappedPathSet CLI TypedPlaced
private def changed (a b : ElfFile) : List Nat :=
  (List.range a.sections.size).filter fun i => a.sections[i]?.map (fun s => (s.name,s.content)) != b.sections[i]?.map (fun s => (s.name,s.content))
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
  let v ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
  let some f := family? pe.elf v | throw (IO.userError "anchor qualification rejected original")
  for n in [34,68,255,256,257] do
    let raw := (if n=34 then "$ORIGIN/../lib/long-directory-name" else "$ORIGIN/" ++ String.ofList (List.replicate (n-8) 'x')).toUTF8
    let e := pe.elf
    let edited := Adapter.toElfFile e (replacePathAt v true raw none)
    let cfg : Options := {forceRpath:=true}
    let some _ := f.checked cfg s raw | throw (IO.userError "fresh spelling failed anchor correspondence")
    let tree := layout cfg e s v raw
    let body := encodeBody tree
    let parsed ← IO.ofExcept ((parseImage body).mapError reprStr)
    let out ← IO.ofExcept (separateOrdinaryPool cfg src e raw)
    let final ← IO.ofExcept ((parseImage out).mapError reprStr)
    unless [e.sections.size,edited.sections.size,tree.sections.size,parsed.sections.size,final.sections.size].all (· == e.sections.size) do throw (IO.userError "section count changed")
    IO.println s!"{n} {repr (changed e edited)} {repr (changed tree parsed)} {repr (changed parsed final)} {decide edited.IsValid} {decide tree.IsValid} {decide final.IsValid} {edited.dynstr.isSome} {e.phdrs.size} {tree.phdrs.size} {out.size} {repr (e.dynstr.map (·.bytes.size))} {repr (edited.dynstr.map (·.bytes.size))} {repr (tree.dynstr.map (·.bytes.size))}"
  let z := (ByteArray.mk #[120,0,121])
  let cfg : Options := {forceRpath:=true}
  IO.println s!"adversaries existing={((f.checked cfg s "_start".toUTF8).isSome)} embeddedNUL={((f.checked cfg s z).isSome)}"
  let args (raw : ByteArray) : FlagArgs := {flags:=["--force-rpath"],values:=[("--set-rpath",.inr raw)]}
  unless (movablePath? (args "xxx".toUTF8) cfg src).isSome do throw (IO.userError "invalid FORCE control")
  let some st := pe.elf.shstrtab | throw (IO.userError "section-name pool")
  let some i := pe.elf.dynstrIdx | throw (IO.userError "dynstr row")
  let t := pe.elf.updateSectionContent i (.strtab st)
  let common := {t with header := {t.header with shstrndx := i.toUInt16}}
  let newer := (".dynstr".toUTF8.push 0).copySlice 0 st.bytes 1 8
  let changed := common.updateSectionContent i (.strtab ⟨newer⟩)
  IO.println s!"normal embeddedNUL={(movablePath? (args z) cfg src).isSome}; shared-name-table original={decide common.IsValid}, pool={common.dynstrIdx}, equalSize={newer.size == st.bytes.size}, abi={decide ((⟨newer⟩ : StringTable).AbiWellFormed)}, namedUnique={decide changed.namedSectionsUnique}, changed={decide changed.IsValid}"
