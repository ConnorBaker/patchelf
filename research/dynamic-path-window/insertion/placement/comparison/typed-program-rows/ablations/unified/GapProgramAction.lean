import SharedRealization
namespace ElfDenotation.GapProgramAction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument NameOnly.RuntimeCore

def word (n : Nat) : Except String (Word .elf64) := do
  return (← boundedWord 8 n).val

/-- One typed PHT realization action, shared by backward and interior backing. -/
def row (rx rw relro : Program) (ri wi li di poolSize dynSize backing i : Nat) (p : Program) : Except String Program := do
  if i == di then
    let off ← word (rw.offset.val-backing)
    let va ← word (rw.address.val-backing)
    let size ← word dynSize
    return { p with offset := off, address := va, physicalAddress := va, fileSize := size, memorySize := size }
  else if i == li then
    let off ← word (relro.offset.val-backing)
    let va ← word (relro.address.val-backing)
    let pa ← word (relro.physicalAddress.val-backing)
    let fs ← word (relro.fileSize.val+backing)
    let ms ← word (relro.memorySize.val+backing)
    return { p with offset := off, address := va, physicalAddress := pa, fileSize := fs, memorySize := ms }
  else if i == wi then
    let off ← word (rw.offset.val-backing)
    let va ← word (rw.address.val-backing)
    let pa ← word (rw.physicalAddress.val-backing)
    let fs ← word (rw.fileSize.val+backing)
    let ms ← word (rw.memorySize.val+backing)
    return { p with offset := off, address := va, physicalAddress := pa, fileSize := fs, memorySize := ms }
  else if i == ri then
    let size ← word (rx.fileSize.val+poolSize)
    return { p with fileSize := size, memorySize := size }
  else return p

def rows (rx rw relro : Program) (ri wi li di poolSize dynSize backing : Nat) (programs : List Program) : Except String (List Program) :=
  programs.zipIdx.mapM fun (p,i) => row rx rw relro ri wi li di poolSize dynSize backing i p
end ElfDenotation.GapProgramAction
