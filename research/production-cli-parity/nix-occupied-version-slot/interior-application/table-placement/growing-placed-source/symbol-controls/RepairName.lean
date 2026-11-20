import Patchelf.Elf.RelocateSymbols
open Patchelf.Elf
namespace FixedOrigin.GrowingNames.SymbolTrace.Licensed
theorem repair_names (before after : ElfFile) (s : Section) (rows : Array Symbol)
    (typed : s.content = .dynsym rows) :
    ∃ ys, (RelocateSymbols.repairSection before after s).content = .dynsym ys ∧
      ys.map Symbol.st_name = rows.map Symbol.st_name := by
  refine ⟨RelocateSymbols.symbolRows before after s rows,?_,?_⟩
  · simp [RelocateSymbols.repairSection,typed]
  · unfold RelocateSymbols.symbolRows
    split
    · simp only [Array.map_map]; rfl
    · rfl
end FixedOrigin.GrowingNames.SymbolTrace.Licensed
#print axioms FixedOrigin.GrowingNames.SymbolTrace.Licensed.repair_names
