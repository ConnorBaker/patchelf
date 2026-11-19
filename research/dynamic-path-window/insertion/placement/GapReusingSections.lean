import HeaderFromSource
import SectionRetainedFields
namespace ElfDenotation.GapReusingSections
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction GapInsertion

/-- Source-side checks on precisely the seven retained columns, with ordered aliases. -/
def keepsSections (source : Buffer) (image : SharedDocument.Image) (fields : List (Nat × Nat)) : Bool :=
  (List.range image.sections.rows.length).all fun i =>
    keepsBytes source image.order fields (image.header.shoff.val+i*64) 16 &&
      keepsBytes source image.order fields (image.header.shoff.val+i*64+40) 24

/-- SAME source predicate's scalar result at every retained section byte. -/
theorem keepsSections_point (checked : keepsSections source image fields = true)
    (i : Nat) (inside : i < image.sections.rows.length) (j : Fin 64)
    (stable : j.val < 16 ∨ 40 ≤ j.val) :
    scalarOverlay image.order fields source.byte (image.header.shoff.val+i*64+j.val) =
      source.byte (image.header.shoff.val+i*64+j.val) := by
  have kept := List.all_eq_true.mp checked i (List.mem_range.mpr inside)
  simp only [Bool.and_eq_true] at kept
  rcases stable with early | late
  · have yes := List.all_eq_true.mp kept.1 j.val (List.mem_range.mpr early)
    simpa only [beq_iff_eq] using yes
  · have bound : j.val-40 < 24 := by have := j.isLt; omega
    have yes := List.all_eq_true.mp kept.2 (j.val-40) (List.mem_range.mpr bound)
    have coordinate : image.header.shoff.val+i*64+40+(j.val-40) = image.header.shoff.val+i*64+j.val := by omega
    simpa only [coordinate,beq_iff_eq] using yes

/-- Actual source-qualified reused construction, header selection, complete SHT
read, and all noncoordinate fields. No target read/check success is a premise. -/
theorem construct_sections
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let fields := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
    keepsBytes source before.image.order fields 0 64 = true →
    keepsSections source before.image fields = true →
    ∃ target, constructReusing source before mode path = .ok target ∧
      ∃ rows, runtimeHeader target = .ok (before.image.order,before.image.header) ∧
        SectionVersions.readSections target before.image.order before.image.header = .ok rows ∧
        rows.map SectionRetainedFields.residual = before.image.sections.rows.map SectionRetainedFields.residual ∧
        rows.map (fun r => SectionVersions.field r .kind) =
          before.image.sections.rows.map (fun r => SectionVersions.field r .kind) := by
  intro fields header sections
  obtain ⟨target,built,sameSize,overlay⟩ := construct_claimed_overlay c
  have sectionFrame (i : Nat) (inside : i < before.image.sections.rows.length) (j : Fin 64)
      (stable : j.val < 16 ∨ 40 ≤ j.val) :
      target.byte (before.image.header.shoff.val+i*64+j.val) =
        source.byte (before.image.header.shoff.val+i*64+j.val) := by
    have rowFits := (source_row_wire source _ _ _ _ (source_section_row before i inside)).1
    change before.image.header.shoff.val+i*64+64 ≤ source.size at rowFits
    have pointFits : before.image.header.shoff.val+i*64+j.val < source.size := by
      have := j.isLt
      omega
    have claim : claimedFileByte before.image (before.image.header.shoff.val+i*64+j.val) := by
      right; right; left
      have := j.isLt
      constructor <;> omega
    rw [overlay _ pointFits claim]
    exact keepsSections_point sections i inside j stable
  obtain ⟨rows,read,residual,kinds⟩ := SectionRetainedFields.observations before (by omega) sectionFrame
  exact ⟨target,built,rows,header_from_claimed before sameSize overlay header,read,residual,kinds⟩
end ElfDenotation.GapReusingSections
