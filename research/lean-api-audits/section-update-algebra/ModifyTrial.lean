import Patchelf.Elf.OpAdapterPreservation
namespace Patchelf.Elf

private theorem asModify (e : ElfFile) (i : Nat) (c : SectionContent) :
  e.updateSectionContent i c = {e with sections := e.sections.modify i (fun s => {s with content := c})} := by
  unfold ElfFile.updateSectionContent Array.modify Array.modifyM
  split <;> simp_all

theorem coreComm (e : ElfFile) (i j : Nat) (ci cj : SectionContent) (hij : i ≠ j) :
    (e.updateSectionContent i ci).updateSectionContent j cj
      = (e.updateSectionContent j cj).updateSectionContent i ci := by
  simp only [asModify]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_modify,List.modify_modify_ne _ _ _ hij]

theorem coreSet (e : ElfFile) (i : Nat) (a b : SectionContent) :
    (e.updateSectionContent i a).updateSectionContent i b = e.updateSectionContent i b := by
  simp only [asModify]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_modify,List.modify_modify_eq]
  rfl

#print axioms coreComm
#print axioms coreSet
end Patchelf.Elf
