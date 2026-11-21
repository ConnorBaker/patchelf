import Joined
open Patchelf.Elf RetagValidity
instance (n h ss) : Decidable (Declared n h ss) := by unfold Declared; infer_instance
def main (files : List String) : IO Unit := do
  for file in files do
    let bytes ← IO.FS.readBinFile file
    let h ← IO.ofExcept ((Parse.parseHeader bytes).mapError reprStr)
    let rows := Decode.decodeShdrs bytes h.shoff.val h.shnum.toNat
    IO.println s!"{file} declared={decide (Declared bytes.size h rows)} wire={repr (validateBytes bytes)}"
