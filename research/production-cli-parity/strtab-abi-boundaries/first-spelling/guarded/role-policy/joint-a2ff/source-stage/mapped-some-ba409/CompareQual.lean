import Ordinary
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI FirstStage ChangedRole
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let path := "/".toUTF8
    let msg {α : Type} (x : Except String α) := match x with | .ok _ => "yes" | .error e => e
    let s ← IO.ofExcept (pathNameSource b)
    IO.println s!"{file}: old_meaning={msg (firstPathMeaning b none)} old_handler_certificate={msg (certificate {} b path)} current={msg (ordinary {} b path)} linked_tables={repr (s.map fun r => r.symbols.map Array.size)}"
