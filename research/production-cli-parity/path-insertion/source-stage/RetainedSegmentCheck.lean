import RetainedSegments
import StagedTables
namespace Patchelf.Research.RetainedSegments
open Elf ClassView ClassWrites ProductionInsertion SourceStage

/-- Fresh actual view and the real retained-check loop both succeed from source geometry. -/
theorem original_checked (v : View) (src : ByteArray) (p : PathPlacement)
    (pool : ClassView.Section) (payload : ByteArray) (free : FreeOwners v src p.ds)
    (fits : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value)
    (g : Geometry v src p) (seen : view src = .ok v)
    (bounds : ∀ i < sourceHeader src .shnum, let s := originalSec src i
      s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size)
    (untouched : ∀ i < sourceHeader src .phnum, i ≠ p.load →
      programs v src p i = originalProg src i)
    (loadKind : ∀ old, v.segments[p.load]? = some old → old.kind = 1)
    (fit : p.off+payload.size ≤ src.size) (resources : Resources v src p payload)
    (headerBefore : le64.header.size ≤ p.off)
    (phBefore : ∀ i < sourceHeader src .phnum,
      sourceHeader src .phoff+i*sourceHeader src .phentsize+le64.program.size ≤ p.off)
    (shAfter : ∀ i < sourceHeader src .shnum,
      p.off+payload.size ≤ sourceHeader src .shoff+i*sourceHeader src .shentsize) :
    ∃ staged, originalStage v src p pool payload = .ok staged ∧ StageReads v src p staged ∧
      (do let checked ← view (copyPool payload staged p.off)
          check v checked src (copyPool payload staged p.off)) = .ok () := by
  obtain ⟨staged,built,reads⟩ := staged_reads v src p pool payload free fits g
  obtain ⟨other,built',bytes⟩ := original_retained v src p pool payload free fits fit resources
  have eq : other = staged := Except.ok.inj (built'.symm.trans built)
  subst other
  have ok : check v (stagedView v src p) src (copyPool payload staged p.off) = .ok () := by
    apply check_success v _ _ _ ?_ bytes
    intro i hi keep
    have read := Array.getElem?_eq_getElem hi
    have different : i ≠ p.load := by
      intro same
      have r : v.segments[p.load]? = some v.segments[i] := by rw [←same]; exact read
      have kind := loadKind v.segments[i] r
      simp [foreign,kind] at keep
    exact ⟨v.segments[i],foreign_segment (source_metadata v src p g seen bounds) read untouched different,rfl⟩
  have copied := view_after_copy staged payload p.off (reads.size ▸ fit)
    reads.magic reads.cls reads.order reads.ver
  simp only [reads.header] at copied
  have parsed := (copied headerBefore phBefore shAfter).trans reads.parsed
  exact ⟨staged,built,reads,by rw [parsed]; exact ok⟩
end Patchelf.Research.RetainedSegments
