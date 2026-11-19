import NamedSectionTable
import SourceAssociated
import AssociatedResolveTransport
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction

abbrev dynamicIndex (before : DirectBoundary.Boundary source) := before.image.layout.binding.index
abbrev poolIndex (before : DirectBoundary.Boundary source) := field before.image.layout.sectionRow .link
abbrev ownedRows (before : DirectBoundary.Boundary source) (d p : Location) :=
  placedRows before.image.sections.rows (dynamicIndex before) (poolIndex before) d p

theorem placed_kind (r : Section) (i : Nat) :
    field (placedRow di pi d p (r,i)) .kind = field r .kind := by
  unfold placedRow
  split <;> first | rfl | split <;> rfl

theorem placed_kinds (rows : List Section) :
    (placedRows rows di pi d p).map (fun r => field r .kind) = rows.map (fun r => field r .kind) := by
  apply List.ext_getElem
  · simp [placedRows]
  · intro i hi hj
    simp only [placedRows,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,placed_kind]

theorem at_coordinates (r : Section) (l : Location)
    (address : l.address < 2^64) (offset : l.offset < 2^64) (size : l.size < 2^64) :
    field (atLocation r l) .address = l.address ∧ field (atLocation r l) .offset = l.offset ∧
    field (atLocation r l) .fileSize = l.size := by
  change l.address % (256^8) = l.address ∧ l.offset % (256^8) = l.offset ∧ l.size % (256^8) = l.size
  exact ⟨Nat.mod_eq_of_lt address,Nat.mod_eq_of_lt offset,Nat.mod_eq_of_lt size⟩

/-- File/word placement resources, including the two NUL observations of the section reader. -/
structure AssociationResources (source : Buffer) (s : ProgramSchedule source.size) (d p : Location) : Prop where
  dynamicAddress : d.address < 2^64
  poolAddress : p.address < 2^64
  dynamicSize : d.size < 2^64
  poolSize : p.size < 2^64
  dynamicPositive : 0 < d.size
  poolPositive : 0 < p.size
  dynamicFit : d.offset+d.size ≤ source.size
  poolFit : p.offset+p.size ≤ source.size
  dynamicWord : d.offset+d.size ≤ 2^64
  poolWord : p.offset+p.size ≤ 2^64
  stride : d.size % 16 = 0
  first : wordAt source s p.offset = 0
  last : wordAt source s (p.offset+p.size-1) = 0

theorem resolve (before : DirectBoundary.Boundary source) (s : ProgramSchedule source.size)
    (res : AssociationResources source s d p) :
    ∃ oldPool, before.image.sections.rows[poolIndex before]? = some oldPool ∧
      AssociatedDynamic.resolve (s.emit source) (ownedRows before d p) = .ok
        (⟨dynamicIndex before,atLocation before.image.layout.sectionRow d⟩,
         ⟨poolIndex before,atLocation oldPool p⟩) ∧
      checkPool (s.emit source) (atLocation oldPool p) = .ok () := by
  obtain ⟨dyn,pool,di,dr,_,selected,dAt,dKind,pAt,pi,pKind,_,_,_,_,_,_,_,_,_,_,_,_,entry⟩ :=
    source_associated_facts before
  have pi' : pool.index = poolIndex before := by simpa only [dr,poolIndex] using pi
  have distinct : pool.index ≠ dyn.index := by
    intro h
    rw [h,dAt] at pAt
    have row := Option.some.inj pAt
    simp only [← row,dKind] at pKind
    contradiction
  have dynamicTarget : (ownedRows before d p)[dyn.index]? = some (atLocation dyn.row d) := by
    have index := List.getElem?_eq_some_iff.mp dAt
    unfold ownedRows
    rw [get_placedRows _ _ index.1,index.2]
    simp only [placedRow,di,↓reduceIte]
  have poolTarget : (ownedRows before d p)[pool.index]? = some (atLocation pool.row p) := by
    have index := List.getElem?_eq_some_iff.mp pAt
    unfold ownedRows
    rw [get_placedRows _ _ index.1,index.2]
    simp only [placedRow,← di,← pi',distinct,↓reduceIte]
  have proper : (s.emit source).size = source.size := by rw [ProgramSchedule.emit,eagerBuffer_eq]
  have dw := res.dynamicWord
  have dp := res.dynamicPositive
  have pw := res.poolWord
  have pp := res.poolPositive
  obtain ⟨_,doff,ds⟩ := at_coordinates dyn.row d res.dynamicAddress (by omega) res.dynamicSize
  obtain ⟨_,poff,ps⟩ := at_coordinates pool.row p res.poolAddress (by omega) res.poolSize
  have first := (emit_wordAt source s p.offset).trans res.first
  have last := (emit_wordAt source s (p.offset+p.size-1)).trans res.last
  have newKind : field (atLocation pool.row p) .kind = 3 := pKind
  have result := AssociatedDynamic.resolve_transport (target := s.emit source) selected pi (placed_kinds before.image.sections.rows)
    dynamicTarget poolTarget rfl newKind (by simpa only [ps] using pp)
    (by simpa only [poff,ps,proper] using res.poolFit)
    (by simpa only [poff,ps] using pw) (by simpa only [poff] using first)
    (by simpa only [poff,ps] using last) (by simpa only [ds] using dp)
    (by simpa only [doff,ds,proper] using res.dynamicFit)
    (by simpa only [doff,ds] using dw) (by simpa only [ds] using res.stride) entry
  refine ⟨pool.row,by simpa only [pi'] using pAt,by simpa only [di,dr,pi'] using result,?_⟩
  simp [checkPool,require,newKind,poff,ps,pp,proper,res.poolFit,pw,last,Pure.pure,Except.pure]

end ElfDenotation.NamedSectionTable
