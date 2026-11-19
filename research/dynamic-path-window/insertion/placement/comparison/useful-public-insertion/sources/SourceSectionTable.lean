import SectionByteResources
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument SectionVersions
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open TypedGapInsertion

def byteAuthority (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat)) (d p : Location)
    (point : Nat) (wanted : UInt8) : Bool :=
  missing before.image.header.phoff.val (before.image.programs.length*56) point &&
  missing d.offset d.size point && missing p.offset p.size point &&
  licensed before.image.order pairs (source.byte point) wanted point

/-- Independently specified section rows, name ranges and source patch collisions.
Neither the named schedule nor emitted bytes are arguments to this predicate. -/
def admits (before : DirectBoundary.Boundary source) (pairs : List (Nat × Nat))
    (di pi : Nat) (d p : Location) : Bool :=
  let image := before.image
  let si := image.header.shstrndx.val
  si != di && si != pi &&
  (image.sections.rows.zipIdx.all fun (row,i) => (List.finRange 64).all fun j =>
    byteAuthority before pairs d p (image.header.shoff.val+i*64+j.val)
      ((Schema.interpret image.order (sectionTable .elf64)).symm (placedRow di pi d p (row,i)) j)) &&
  (image.sections.rows[si]?.all fun pool => (List.range (field pool .fileSize)).all fun j =>
    let q := field pool .offset+j
    byteAuthority before pairs d p q (source.byte q))

theorem resources_of_source
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let backing := sourceBacking reuse source before mode path rw relro wi li
    let d : Location := ⟨rw.offset.val-backing,rw.address.val-backing,requestedDynamicSize before mode path,0⟩
    let p : Location := ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,requestedPoolSize before mode path,0⟩
    let pairs := (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17
    ∀ dIndex pIndex, admits before pairs dIndex pIndex d p = true →
    ∃ writes, scheduleWithReuse reuse source before mode path = .ok writes ∧
      TableResources before writes dIndex pIndex d p := by
  intro backing d p pairs dIndex pIndex accepted
  obtain ⟨prep,_,comp,_,writes,programs,post,rows,pool,hwrite,act,hpht,hsuf,hrows,hpool,hpost⟩ := payload_schedule c
  have pSize : prep.val.pool.bytes.size = p.size := prep.property.pool_size
  have dSize : comp.wireRows.length*16 = d.size := by
    change comp.wireRows.length*16 = requestedDynamicSize before mode path
    rw [TerminatedDynamic.wireRows_length,prep.property.count]; rfl
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp act).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  have applyByte (point : Nat) (inside : point < source.size) (wanted : UInt8)
      (auth : byteAuthority before pairs d p point wanted = true) :
      wordAt source writes point = wanted := by
    simp only [byteAuthority,Bool.and_eq_true] at auth
    rcases auth with ⟨⟨⟨phtFree,dFree⟩,poolFree⟩,scalar⟩
    have read := point_license source before.image.order pairs _ comp.wireRows _ writes.pht post rows pool
      hpht hpost hrows hpool (fun q hq => c.scalarResources q (List.mem_of_mem_drop hq))
      inside (by simpa only [List.length_map,count] using phtFree) (by simpa only [dSize] using dFree)
      (by simpa only [pSize] using poolFree) scalar
    simpa only [←hsuf] using read
  simp only [admits,Bool.and_eq_true,bne_iff_ne] at accepted
  rcases accepted with ⟨⟨⟨hsd,hsp⟩,hrow⟩,hnames⟩
  refine ⟨writes,hwrite,hsd,hsp,?_,?_⟩
  · intro i hi j
    have mem : (before.image.sections.rows[i],i) ∈ before.image.sections.rows.zipIdx := by
      apply List.mem_iff_getElem.mpr
      exact ⟨i,by simpa only [List.length_zipIdx],by simp⟩
    have auth := List.all_eq_true.mp (List.all_eq_true.mp hrow _ mem) j (by simp)
    have bounded := (source_row_wire source _ _ _ _ (source_section_row before i hi)).1
    change before.image.header.shoff.val+i*64+64 ≤ source.size at bounded
    exact applyByte _ (by have := j.isLt; omega) _ auth
  · intro namePool selected j
    rw [selected] at hnames
    have auth := List.all_eq_true.mp hnames j.val (List.mem_range.mpr j.isLt)
    by_cases bound : field namePool .offset+j.val < source.size
    · exact applyByte _ bound _ auth
    · simp only [wordAt,Buffer.byte,bound,↓reduceDIte]
end ElfDenotation.NamedSectionTable
