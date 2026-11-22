import Patchelf.CLI.PathRows
open Patchelf.Elf Patchelf.CLI
namespace OrderedCut

theorem overwrite (e : ElfFile) (i : Nat) (a b : SectionContent) :
    (e.updateSectionContent i a).updateSectionContent i b = e.updateSectionContent i b := by
  by_cases h : i < e.sections.size <;> simp [ElfFile.updateSectionContent, h]

theorem pool (e : ElfFile) (rows : Array DynEntry) (i : Nat) (a b : StringTable)
    (elect : e.dynstrIdx = some i) :
    (dynamicTableImage e rows (some a)).updateSectionContent i (.strtab b)
      = dynamicTableImage e rows (some b) := by
  simp only [dynamicTableImage, elect, Adapter.applyOpt]
  exact overwrite .. 

end OrderedCut
