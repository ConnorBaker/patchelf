import Elected
open Patchelf Elf ClassView CLI Encoder Writer MappedPathSet
namespace OriginalField
def cutImage (l : ElfFile) (d : Nat) (rows : Array DynEntry) (i k : Nat) (row : DynEntry) (accepts : Nat → Bool) :=
  if accepts i then l else l.updateSectionContent d (.dynamic ((rows.eraseIdxIfInBounds i).insertIdxIfInBounds k row))

theorem cutGrid (l : ElfFile) (d i k : Nat) (rs : Array DynEntry) (area : Span) (row : DynEntry) (accepts : Nat → Bool)
    (tableEq : table l i=some (d,area,i,rs,row)) (chosen : choose i (rs.eraseIdxIfInBounds i).size accepts=some k) :
    let out := cutImage l d rs i k row accepts
    ∃ h : d<out.sections.size, out.sections[d].content=.dynamic ((rs.eraseIdxIfInBounds i).insertIdxIfInBounds k row) ∧
      out.sections[d].offset.val=area.pos := by
  obtain ⟨hd,body,offset,cell,_⟩ := grid tableEq
  cases hit : accepts i
  · simp only [cutImage,hit,Bool.false_eq_true,if_false]
    let c := SectionContent.dynamic ((rs.eraseIdxIfInBounds i).insertIdxIfInBounds k row)
    have h : d<(l.updateSectionContent d c).sections.size := by simpa using hd
    have sec := ElfFile.updateSectionContent_getElem_self l d c hd h
    exact ⟨h,congrArg Elf.Section.content sec,(congrArg (fun s : Elf.Section => s.offset.val) sec).trans offset⟩
  · simp only [choose,hit,if_true,Option.some.injEq] at chosen
    subst k
    simpa only [cutImage,hit,if_true,reinsert cell] using ⟨hd,body,offset⟩

end OriginalField
