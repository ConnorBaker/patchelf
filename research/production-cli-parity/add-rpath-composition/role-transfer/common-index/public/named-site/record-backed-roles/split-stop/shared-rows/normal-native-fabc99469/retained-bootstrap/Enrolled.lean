import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf ClassView Patchelf.CLI

def main (args : List String) : IO UInt32 := do
  let mode :: argv := args | throw (IO.userError "supply an enrollment and ordinary argv")
  if mode == "none" then return ← runFlags argv
  let watched ← if mode == "header" then pure [] else do
    let some va := mode.toNat? | throw (IO.userError "invalid registered virtual address")
    pure [va]
  runFlags argv false (fun _ => some ⟨BootstrapPrefix.compiledAt ⟨0x20980,160⟩ 0x1c2d0,watched⟩)
