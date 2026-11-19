import StagedBindings

namespace Patchelf.Research.SourceStage
open Elf ClassView

/-- Preexisting sections fit the input and the new pool fits its chosen interval.
    These two source bounds suffice for the staged parser's complete SHT traversal. -/
theorem planned_section_bounds (placement : SectionPlacement v src p pool)
    (source : v = metadata (sourceHeader src) (originalProg src) (originalSec src))
    (old : ∀ i < sourceHeader src .shnum, let s := originalSec src i
      s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size)
    (poolFit : p.off+p.poolSize ≤ src.size) :
    ∀ i < sourceHeader src .shnum, let s := sections v src p i
      s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size := by
  intro i hi
  have indexed := congrArg (fun (rows : Array ClassView.Section) => rows[i]?) (placed_sections placement source)
  rw [congrArg View.sections source] at indexed
  simp only [metadata,table_get,if_pos hi,Array.getElem?_map,Option.map_some,Option.some.injEq] at indexed
  have k := congrArg ClassView.Section.kind indexed
  have pos := congrArg (fun s : ClassView.Section => s.file.pos) indexed
  have len := congrArg (fun s : ClassView.Section => s.file.len) indexed
  by_cases moved : (sectionAt (originalSec src i) == pool) = true
  · simp only [moveSection,moved,ite_true] at k pos len
    simp only [sectionAt] at k pos len
    right
    change sections v src p i .offset + sections v src p i .fileSize ≤ _
    rwa [pos,len]
  · simp only [moveSection,if_neg moved] at k pos len
    simp only [sectionAt] at k pos len
    change sections v src p i .kind = 8 ∨ sections v src p i .offset + sections v src p i .fileSize ≤ _
    rw [k,pos,len]
    exact old i hi
end Patchelf.Research.SourceStage
