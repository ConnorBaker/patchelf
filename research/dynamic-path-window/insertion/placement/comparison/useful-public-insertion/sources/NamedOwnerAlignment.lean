import NamedSectionLayout
import CheckedGapInsertion
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction
open CheckedGapInsertion

/-- The elected row's retained alignment declaration constrains its new virtual address. -/
def addressAligned (rows : List Section) (index address : Nat) : Prop :=
  ∀ r, rows[index]? = some r → field r .kind ≠ 0 → field r .alignment ≠ 0 →
    address % field r .alignment = 0

private theorem moved_aligned (r : Section) (loc : Location) (old : sectionAligned r = true)
    (width : loc.address < 2^64) (residue : field r .kind ≠ 0 → field r .alignment ≠ 0 →
      loc.address % field r .alignment = 0) : sectionAligned (atLocation r loc) = true := by
  have addr : field (atLocation r loc) .address = loc.address :=
    Nat.mod_eq_of_lt width
  have kind : field (atLocation r loc) .kind = field r .kind := rfl
  have decl : field (atLocation r loc) .alignment = field r .alignment := rfl
  simp only [sectionAligned,kind,decl,addr,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at *
  rcases old with skip | ⟨pow,_⟩
  · exact Or.inl skip
  · by_cases skip : field r .kind = 0 ∨ field r .alignment = 0
    · exact Or.inl skip
    · exact Or.inr ⟨pow,residue (fun h => skip (.inl h)) (fun h => skip (.inr h))⟩

/-- The actual alignedImage check follows from the two moved declarations and
the selected DYNAMIC's eight-byte file and virtual residues. -/
theorem aligned_image (before : DirectBoundary.Boundary source) (after : Image) (d p : Location)
    (rows : after.sections.rows = ownedRows before d p) (offset : after.layout.program.offset.val = d.offset)
    (addr : after.layout.program.address.val = d.address) (old : alignedImage before.image = true)
    (dw : d.address < 2^64) (pw : p.address < 2^64)
    (dr : addressAligned before.image.sections.rows (dynamicIndex before) d.address)
    (pr : addressAligned before.image.sections.rows (poolIndex before) p.address)
    (file8 : d.offset % 8 = 0) (addr8 : d.address % 8 = 0) : alignedImage after = true := by
  simp only [alignedImage,Bool.and_eq_true,beq_iff_eq] at old ⊢
  refine ⟨⟨?_,by rwa [offset]⟩,by rwa [addr]⟩
  rw [rows]
  apply List.all_eq_true.mpr
  intro r mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have bound : i < before.image.sections.rows.length := by simpa [ownedRows,placedRows] using hi
  have selected : before.image.sections.rows[i]? = some before.image.sections.rows[i] := by simp [bound]
  have orig := List.all_eq_true.mp old.1.1 _ (List.getElem_mem bound)
  have here := get_placedRows (di := dynamicIndex before) (pi := poolIndex before) (d := d) (p := p)
    before.image.sections.rows i bound
  have target : (ownedRows before d p)[i]? = some r := List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
  rw [show ownedRows before d p = _ from rfl,here] at target
  cases Option.some.inj target
  unfold placedRow
  split
  · rename_i hd
    exact moved_aligned _ _ orig dw (dr _ (hd ▸ selected))
  · split
    · rename_i hp
      exact moved_aligned _ _ orig pw (pr _ (hp ▸ selected))
    · exact orig
end ElfDenotation.NamedSectionTable
