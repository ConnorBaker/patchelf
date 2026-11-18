import GlibcPHTObserver
import AfterHeaderPage

namespace ElfDenotation.GlibcPHTObserver
open NameOnly.RuntimeCore

theorem later_page_noncover (positive : 0 < page)
    (later : phoff / page < p.offset.val / page) :
    covers page phoff phnum p = false := by
  have after : phoff < mapOff page p :=
    (Nat.div_lt_iff_lt_mul positive).mp later
  have notBefore : ¬ mapOff page p ≤ phoff := by omega
  simp [covers, notBefore]

/-- The allocator's actual page constraint rules out PHT selection, regardless
of this row's virtual address, file extent, flags or LOAD/non-LOAD kind. -/
theorem afterHeaderPage_noncover (alignPositive : 0 < alignment)
    (pagePositive : 0 < page)
    (offset : p.offset.val =
      CongruentPlacement.afterHeaderPage fileEnd old alignment phoff page) :
    covers page phoff phnum p = false := by
  apply later_page_noncover pagePositive
  rw [offset]
  exact (CongruentPlacement.afterHeaderPage_constraints fileEnd old phoff
    alignPositive pagePositive).2.2

theorem afterHeaderPage_skip (alignPositive : 0 < alignment)
    (pagePositive : 0 < page)
    (offset : p.offset.val =
      CongruentPlacement.afterHeaderPage fileEnd old alignment phoff page) :
    scan page phoff phnum (p :: tail) = scan page phoff phnum tail :=
  skip_noncover (afterHeaderPage_noncover alignPositive pagePositive offset)

/-- A shared ordered priorRows cannot distinguish suffixes with equal selection. -/
theorem prefix_scan_congr (priorRows : List Program)
    (same : scan page phoff phnum left = scan page phoff phnum right) :
    scan page phoff phnum (priorRows ++ left) =
      scan page phoff phnum (priorRows ++ right) := by
  induction priorRows with
  | nil => exact same
  | cons p ps ih => simp only [List.cons_append, scan, ih]

/-- Replacing a previously non-covering row with the allocator's new backing
preserves the full ordered selection when priorRows and tail are unchanged. -/
theorem replace_afterHeaderPage (alignPositive : 0 < alignment)
    (pagePositive : 0 < page)
    (oldNoncover : covers page phoff phnum oldRow = false)
    (offset : newRow.offset.val =
      CongruentPlacement.afterHeaderPage fileEnd old alignment phoff page)
    (priorRows tail : List Program) :
    scan page phoff phnum (priorRows ++ oldRow :: tail) =
      scan page phoff phnum (priorRows ++ newRow :: tail) := by
  apply prefix_scan_congr
  rw [skip_noncover oldNoncover,
    afterHeaderPage_skip alignPositive pagePositive offset]

end ElfDenotation.GlibcPHTObserver
