import SectionPointGeometry
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore SectionVersions SharedDocument
open SharedFormat ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion TypedGapInsertion

def numericPoint (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat)) (d p : Location)
    (q : Nat) (role : Option (Nat × Nat)) : Bool :=
  missing before.image.header.phoff.val (before.image.programs.length*56) q &&
  missing d.offset d.size q && missing p.offset p.size q && coversRole pairs q role

/-- Only integer indices, spans, scalar coordinates and numeric role values are tested. -/
def numeric (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat))
    (di pi : Nat) (d p : Location) : Bool :=
  let img := before.image
  let si := img.header.shstrndx.val
  si != di && si != pi &&
  ((List.range img.sections.rows.length).all fun i =>
    let base := img.header.shoff.val+i*64
    (List.finRange 64).all fun j => numericPoint before pairs d p (base+j.val) (rowLane base i di pi d p j)) &&
  (img.sections.rows[si]?.all fun pool => (List.range (field pool .fileSize)).all fun j =>
    numericPoint before pairs d p (field pool .offset+j) none)

theorem source_point (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat))
    (d p : Location) (q : Nat) (role : Option (Nat × Nat))
    (accept : numericPoint before pairs d p q role = true) :
    byteAuthority before pairs d p q (demandByte before.image.order (source.byte q) q role) = true := by
  simp only [numericPoint,Bool.and_eq_true] at accept
  simp only [byteAuthority,Bool.and_eq_true]
  exact ⟨accept.1,licensed_of_coversRole _ _ _ _ accept.2⟩

theorem admits_of_numeric (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat))
    (di pi : Nat) (d p : Location) (accept : numeric before pairs di pi d p = true) :
    admits before pairs di pi d p = true := by
  simp only [numeric,Bool.and_eq_true] at accept
  simp only [admits,Bool.and_eq_true]
  obtain ⟨⟨⟨hd,hp⟩,rows⟩,names⟩ := accept
  refine ⟨⟨⟨hd,hp⟩,List.all_eq_true.mpr ?_⟩,?_⟩
  · rintro ⟨r,i⟩ mem
    obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp mem
    have bound : n < before.image.sections.rows.length := by simpa only [List.length_zipIdx] using hn
    simp only [List.getElem_zipIdx,Nat.zero_add,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl⟩
    apply List.all_eq_true.mpr
    intro j _
    have selected := List.all_eq_true.mp (List.all_eq_true.mp rows n (List.mem_range.mpr bound)) j (by simp)
    have auth := source_point _ _ _ _ _ _ selected
    have src := source_section_wire before n bound j
    change sectionWire _ _ j = source.byte (before.image.header.shoff.val+n*64+j.val) at src
    rw [←src,row_lane_wire] at auth
    exact auth
  · cases h : before.image.sections.rows[before.image.header.shstrndx.val]? with
    | none => rfl
    | some pool =>
      rw [h] at names
      apply List.all_eq_true.mpr
      intro j mem
      have sel := List.all_eq_true.mp names j mem
      exact source_point _ _ _ _ _ none sel
end ElfDenotation.NamedSectionTable
