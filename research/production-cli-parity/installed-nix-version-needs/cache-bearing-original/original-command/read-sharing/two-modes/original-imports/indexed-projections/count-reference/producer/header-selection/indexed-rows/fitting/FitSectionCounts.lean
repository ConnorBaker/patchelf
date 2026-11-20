import ViewSectionRows
import ErasedVersionSections
open Patchelf.Elf ClassView StoredNeeded ResolutionCache
namespace CacheRoles

/-- Preserve sh_info only at ordinals actually read in the selected section table. -/
theorem fit_section_count (seen : view clean = .ok v) (held : Licensed clean fit [v.sht])
    (j : Nat) (inside : j < v.sections.size) :
    countAt v (emit clean fit) j = countAt v clean j := by
  have shape := (section_header_selection seen).2.2
  have count := viewTables_section_count seen
  have len : v.sht.len = v.sections.size*v.format.sectionTable.size := by
    rw [count]; exact congrArg Span.len shape
  have rowBound := Nat.mul_le_mul_right v.format.sectionTable.size (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at rowBound
  have loc := v.format.sectionTable.locate_bounds (v.shBase j) .info
  dsimp [View.shBase] at loc
  exact v.sht.read_congr (emit_read held (by simp)) (held.2 _ (by simp)).1 emit_size _ _ _
    (by dsimp [View.shBase]; omega) (by dsimp [View.shBase]; omega)

/-- Resolve the fitted leg once at the same elected view, across the combined schedule. -/
theorem fit_section_roots (src : ByteArray) (erase fit : Words)
    (seen : view (emit src erase) = .ok v) (held : Licensed (emit src erase) fit [v.sht])
    (valid : Licensed src (fit++erase) []) :
    roots v (fun i => Projection.field src (fit++erase) v.format v.format.sectionTable (v.shBase i) .info) =
      roots v (countAt v (emit src erase)) := by
  unfold roots
  have ext {α β : Type} (xs : List α) (f g : α → Option β) (same : ∀ a ∈ xs, f a = g a) :
      xs.filterMap f = xs.filterMap g := by
    simpa [List.filterMap_map] using congrArg (List.filterMap id) (List.map_congr_left same)
  apply ext
  intro pair member
  have inside := Array.snd_lt_of_mem_zipIdx (Array.mem_toList_iff.mp member)
  have cnt := fit_section_count seen held pair.2 (by simpa using inside)
  rw [show emit (emit src erase) fit = emit src (fit++erase) by simp [emit,List.foldr_append]] at cnt
  unfold rootAt
  simp only [← Projection.field_eq valid]
  rw [show v.format.field (emit src (fit++erase)) v.format.sectionTable (v.shBase pair.2) .info =
    countAt v (emit src erase) pair.2 from cnt]
end CacheRoles
#print axioms CacheRoles.fit_section_roots
