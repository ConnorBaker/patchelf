import ShiftedRows
import BackingLaw

namespace Patchelf.Research.BackingChoice
open Elf Elf.ClassView Elf.StoredNeeded ShiftedRows

theorem scalar_rows (f : Format) (area : Span) (kept : List StoredRunpath.Row)
    (lic : Licensed src ws reads) (assigned : ∀ w ∈ scalarCells f area kept, w ∈ ws)
    (inside : area.within src.size) (whole : area.len % f.dynamic.size = 0)
    (room : kept.length < area.len / f.dynamic.size)
    (live : ∀ r ∈ kept, r.1 ≠ 0 ∧ r.1 < 256^f.word ∧ r.2 < 256^f.word) :
    f.rows (emit src ws) area = .ok kept.toArray := by
  apply ShiftedRows.rows f area kept lic inside whole room live
  · intro i
    have mem : (kept[i.val],i.val) ∈ kept.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.2 (getElem?_pos ..)
    constructor <;> apply assigned <;> apply List.mem_append_left <;>
      apply List.mem_flatMap.mpr <;> exact ⟨_,mem,by simp [fieldWord,ShiftedRows.location]⟩
  · apply assigned
    exact List.mem_append_right _ (List.mem_singleton_self _)

theorem Placement.actual_rows {p : Placement} (rows : p.rowFits) (fit : p.fits src) :
    p.format.rows (p.output src) p.dynamic = .ok p.kept.toArray :=
  scalar_rows p.format p.dynamic p.kept (p.license fit) (fun _ h => List.mem_append_left _ h)
    (by simpa [p.backing_size fit] using rows.1) rows.2.1 rows.2.2.1 rows.2.2.2

theorem remove_rows (source : placement src page = .ok p) (rows : p.rowFits) (fit : p.fits src) :
    ∃ out, remove src page = .ok out ∧ p.format.rows out p.dynamic = .ok p.kept.toArray :=
  ⟨_,useful source rows fit,p.actual_rows rows fit⟩

end Patchelf.Research.BackingChoice
#print axioms Patchelf.Research.BackingChoice.remove_rows
