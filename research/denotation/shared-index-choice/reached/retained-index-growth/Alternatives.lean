import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (args : List String) : IO Unit := do
  let [source, offered] := args | throw <| IO.userError "original and proposed ELF required"
  let b ← IO.FS.readBinFile source
  let e := (← IO.ofExcept ((parse b).mapError parseErrorMessage)).elf
  let t := (← IO.ofExcept ((parse (← IO.FS.readBinFile offered)).mapError parseErrorMessage)).elf
  IO.println s!"PoolGrowth.extend? {(PoolGrowth.extend? e t).isSome}"
  match replaceSlot b "$ORIGIN:x".toUTF8 false with
  | .error why => IO.println s!"ClassView.replaceSlot: {why}"
  | .ok out =>
    let f := (← IO.ofExcept ((parse out).mapError parseErrorMessage)).elf
    IO.println s!"ClassView.replaceSlot: row indices {repr ((f.dynamic.getD #[]).filterMap (fun d => if d.tag == .runpath then some d.value else none))}"
