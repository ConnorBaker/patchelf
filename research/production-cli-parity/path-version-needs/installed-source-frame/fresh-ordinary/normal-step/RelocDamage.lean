import MovedRelocations
import SelectedPlacement
open Patchelf.Elf Patchelf.CLI VersionSupport.MovedPool Patchelf.Research.MovedRelocations
def main (args : List String) : IO Unit := do
  let file :: requests := args | throw (IO.userError "FILE REQUESTS")
  let src ← IO.FS.readBinFile file
  let .ok parsed := parse src | throw (IO.userError "parse")
  let e := parsed.elf
  let .ok v := Adapter.ofElfFile e | throw (IO.userError "adapter")
  if dyn : v.dynamic.isSome then
    for request in requests do
      let text ← IO.FS.readBinFile request
      let edited := Adapter.toElfFile e (replacePathBytes src e v false text dyn none)
      let shared := selected none src e edited
      let t := planned none src e edited shared
      let some i := t.sections.findIdx? (fun sec => sec.type == Layout.ShType.SHT_RELA) | throw (IO.userError "no RELA")
      let some sec := t.sections[i]? | throw (IO.userError "missing RELA")
      let .raw tag ok buf := sec.content | throw (IO.userError "RELA not raw")
      let bad := {sec with content := .raw tag ok (buf.set! 0 (buf[0]! ^^^ 1))}
      let corrupt := {t with sections := t.sections.set! i bad}
      match certify src corrupt with
      | .error "relocation bytes changed" => IO.println s!"{request} changed first RELA record refused"
      | .error why => throw (IO.userError why)
      | .ok _ => throw (IO.userError "damaged RELA admitted")
  else throw (IO.userError "no dynamic")
