import SourceRetainedContext
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable SharedLoadGeometry

abbrev ProgramAction (_c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (programs : List Program) := GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true src before mode path rw relro wi li)
      before.image.programs = .ok programs

structure MappedSpan (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (address width off : Nat) : Prop where
  singleton : sourceOffsets before.image.programs rw rx wi ri (sourceBacking true src before mode path rw relro wi li)
    (requestedPoolSize before mode path) address width = [off]
  noWrap : address+width ≤ 2^64
  fits : off+width ≤ src.size

theorem MappedSpan.mapped {programs : List Program} (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (act : ProgramAction c programs)
    (noWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (s : MappedSpan c address width off) :
    mapped (segments programs) address width = .ok off := by
  obtain ⟨e,ok,offEq⟩ := map_source_span c (GapProgramAction.action_geometry c act noWrap).1
    (target := src) rfl s.singleton s.noWrap s.fits
  have h := mapExtent_fields ok
  simpa only [h.1,h.2,offEq] using e.mapping

/-- This sufficient family elects the unique source RX for every observed code interval. -/
theorem exec_selected {programs : List Program} (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (act : ProgramAction c programs)
    (noWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (s : MappedSpan c address width off) (distinct : ri ≠ wi)
    (lo : rx.address.val ≤ address) (hi : address+width ≤ rx.address.val+(rx.fileSize.val+requestedPoolSize before mode path)) :
    ∃ owner, programs.filter (candidate address width) = [owner] ∧ owner.flags.val.testBit 0 = true := by
  have rxMem := GapSourceGeometry.selected_mem
    (test := fun p => p.kind.val == 1 && p.flags.val == 5) c.rxSelected
  obtain ⟨riBound,atRx⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp rxMem.1)
  have rxGood : rx.kind.val = 1 ∧ rx.flags.val = 5 := by simpa using rxMem.2
  have rel := List.mapM_eq_ok_iff_forall₂.mp act
  have shape := (GapProgramAction.action_geometry c act noWrap).1
  have n : before.image.programs.length = programs.length := by simpa using shape.length_eq
  have enough : ri < programs.length := by omega
  have item := rel.get (by simpa using riBound) enough
  have geom := shape.get (by simpa using riBound) enough
  simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add,atRx] at item geom
  have flags := congrArg Fin.val (GapProgramAction.row_permissions item).2
  obtain ⟨ad,_,file⟩ := geom.2 rxGood.1
  simp only [distinct,↓reduceIte] at ad file
  have kind : programs[ri].kind.val = 1 := (congrArg Fin.val geom.1).trans rxGood.1
  have cover : candidate address width programs[ri] = true := by simp [candidate,kind,ad,file,lo,hi]
  refine ⟨_,mapped_unique_owner (s.mapped c act noWrap) (List.getElem_mem enough) cover,?_⟩
  rw [flags,rxGood.2]
  rfl
end ElfDenotation.TypedGapInsertion.ContextReads
