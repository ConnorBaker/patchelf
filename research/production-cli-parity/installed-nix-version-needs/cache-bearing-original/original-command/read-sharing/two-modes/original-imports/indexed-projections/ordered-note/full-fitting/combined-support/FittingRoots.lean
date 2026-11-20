import PrefixSections
import FullFittingSections
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

/-- The actual fitting source is the erased split body. Its successful reader elects
the same ordered VERNEED areas, linked pool kinds and ranges, and counts as the original. -/
theorem FullOutput.fittingRoots (q : FullOutput force src text pe dest files)
    (held : Licensed src q.b.x.val [⟨40,8⟩]) (oldFmt : q.b.old.format = le64)
    (newFmt : q.b.v.format = le64) (req : NeedSource pe.elf src q.b.g.sh q.b.n)
    (quiet : ∀ h : q.b.n < q.b.old.sections.size, q.b.old.sections[q.b.n].kind ≠ 0x6ffffffe) :
    q.a.a.v.format = q.b.old.format ∧
      roots q.a.a.v (countAt q.a.a.v (emit (FileTrailer.split src pe.elf).body q.a.a.x.val)) =
        roots q.b.old (countAt q.b.old src) := by
  have origins := q.b.sectionOrigins pe q.parseOriginal held oldFmt newFmt
  obtain ⟨off,cap,_⟩ := geometrySection _ _ _ _ q.a.a.geometryRead
  obtain ⟨off',_,_⟩ := geometrySection _ _ _ _ q.b.geometryRead
  have room : q.b.v.sht.pos+q.b.v.sections.size*64 ≤ (FileTrailer.split src pe.elf).body.size := by
    rw [origins.newOrigin,origins.newCount,off',← off]; omega
  have pre := erasedPrefix q.a.a.valid
  rw [← q.words] at pre
  have ready := q.a.a.realize.2.1
  rw [← q.words] at ready
  obtain ⟨fmt,ord⟩ := prefixRoots pre q.a.a.enough ready q.b.realize.2.1 newFmt room
  have er := q.b.orderedRoots origins req (quiet _)
  simp only [← ResolutionCache.Projection.field_eq q.b.valid] at er
  rw [← q.words]
  exact ⟨fmt.trans (newFmt.trans oldFmt.symm),ord.trans er⟩

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.FullOutput.fittingRoots
