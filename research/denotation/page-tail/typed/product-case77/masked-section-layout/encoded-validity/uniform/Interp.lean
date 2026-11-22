import UniformFamily
open Patchelf Elf ClassView CLI TypedPlaced
def main (argv : List String) : IO Unit := do
  let [src] := argv | throw (IO.userError "case77")
  let original ← IO.FS.readBinFile src
  let pe ← IO.ofExcept ((parse original).mapError reprStr)
  let some ⟨st⟩ := pe.elf.shstrtab | throw (IO.userError "shstrtab")
  let some idx := pe.elf.sections[pe.elf.header.shstrndx.toNat]? | throw (IO.userError "name row")
  let some namePos := (⟨st⟩ : StringTable).findOffsetOf ".got.plt".toUTF8 | throw (IO.userError ".got.plt")
  let variant := (".interp".toUTF8.push 0).copySlice 0 original (idx.offset.val+namePos) 8
  let fresh := "$ORIGIN/../lib/long-directory-name".toUTF8
  let q ← IO.ofExcept ((parse variant).mapError reprStr)
  let v ← IO.ofExcept ((Adapter.ofElfFile q.elf).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource variant) | throw (IO.userError "path")
  let some f := family? q.elf v | throw (IO.userError "anchor")
  let cfg : Options := {forceRpath:=true}
  let out := separateOrdinaryPool cfg variant q.elf fresh
  IO.FS.writeBinFile (src++".interp") variant
  if let .ok bs := out then IO.FS.writeBinFile (src++".interp.out") bs
  IO.println s!"source-valid={(validateBytes variant).isOk} typedInterp={v.interp.isSome} per-request={(f.checked cfg s fresh).isSome} uniform={f.uniform?.isSome} placed={out.isOk} validated-output={out.toOption.any fun bs => (validateBytes bs).isOk}"
