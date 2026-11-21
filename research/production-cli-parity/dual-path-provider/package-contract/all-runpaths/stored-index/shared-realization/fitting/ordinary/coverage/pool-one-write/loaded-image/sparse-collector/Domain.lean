import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView

def main (args : List String) : IO Unit := do
  let bytes ← IO.FS.readBinFile args[0]!
  let v ← IO.ofExcept (view bytes)
  let bound := 256^v.format.word
  for (what,l) in [("mapped-zero",LoadPages.mk ⟨0,0⟩ 0 ⟨bound,8⟩ true false),
                   ("mapped-file",LoadPages.mk ⟨bound,8⟩ 0 ⟨0,0⟩ true true)] do
    match objectPayload v bytes [l] ⟨bound,8⟩ with
    | .ok _ => IO.println s!"{what} fabricated outside width admitted"
    | .error why => IO.println s!"{what} {why}"
