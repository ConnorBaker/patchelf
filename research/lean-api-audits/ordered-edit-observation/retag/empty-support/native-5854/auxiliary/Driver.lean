import Patchelf.Elf.Validate
import Patchelf.Elf.Splice
open Patchelf.Elf

theorem empty_splice (bs : ByteArray) (off : Nat) :
    Encoder.splice bs off ByteArray.empty = bs := by
  rw [Encoder.splice_eq]
  split <;> simp_all

#print axioms empty_splice

def main (args : List String) : IO Unit := do
  for name in args do
    let bs ← IO.FS.readBinFile name
    let result := validateBytes bs
    IO.println s!"{name}: {repr result}"
    match parse bs with
    | .error err => IO.println s!"parse: {repr err}"
    | .ok p => IO.println s!"sections={decide p.elf.sectionsNonOverlapping} shdr={decide p.elf.shdrSectionDisjoint}"
