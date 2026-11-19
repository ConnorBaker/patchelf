import GapInsertion
namespace ElfDenotation.GapExpectedPrograms
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
/-- Explicit low64 encoding; source resource bounds recover the untruncated value. -/
def word (n : Nat) : Word .elf64 := ⟨n % 256^8,Nat.mod_lt _ (by decide)⟩
@[simp] theorem word_val (n : Nat) (fits : n < 256^8) : (word n).val = n := Nat.mod_eq_of_lt fits
/-- SAME indexed scalar patches, with the writer's last-assignment priority. -/
def row (rx rw relro : Program) (ri wi li di poolSize dynSize i : Nat) (p : Program) : Program :=
  if i == di then {p with offset := word (rw.offset.val-dynSize), address := word (rw.address.val-dynSize),physicalAddress := word (rw.address.val-dynSize), fileSize := word dynSize,memorySize := word dynSize}
  else if i == li then {p with offset := word (rw.offset.val-dynSize), address := word (rw.address.val-dynSize),physicalAddress := word (relro.physicalAddress.val-dynSize), fileSize := word (relro.fileSize.val+dynSize),memorySize := word (relro.memorySize.val+dynSize)}
  else if i == wi then {p with offset := word (rw.offset.val-dynSize), address := word (rw.address.val-dynSize),physicalAddress := word (rw.physicalAddress.val-dynSize), fileSize := word (rw.fileSize.val+dynSize),memorySize := word (rw.memorySize.val+dynSize)}
  else if i == ri then {p with fileSize := word (rx.fileSize.val+poolSize), memorySize := word (rx.fileSize.val+poolSize)} else p

def rows (rx rw relro : Program) (ri wi li di poolSize dynSize : Nat)
    (programs : List Program) : List Program :=
  programs.zipIdx.map fun (p,i) => row rx rw relro ri wi li di poolSize dynSize i p
end ElfDenotation.GapExpectedPrograms
