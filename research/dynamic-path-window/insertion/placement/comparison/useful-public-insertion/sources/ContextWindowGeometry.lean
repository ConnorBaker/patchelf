import ContextMapGeometry
import NamedPointAuthority
import SectionNumericGeometry
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable

/-- Numeric positions and requested word identities. No scheduled writes, emitted
bytes, or target reader are present. Equal scalar occurrences for the same GOT
word are admissible. Watch and code use a conservative untouched source span. -/
structure WindowGeometry
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (watch : InsertionContext.Watch) (wr gr : Section) (name : Text) : Prop where
  watchSelected : (ownedRows before (versionLocations c).1 (versionLocations c).2).filter (watchRow watch) = [wr]
  positive : 0 < watch.size
  gotSelected : ((ownedRows before (versionLocations c).1 (versionLocations c).2).zip before.image.sections.names).filter gotName = [(gr,name)]
  gotPos : field gr .offset = got
  codeSelected : (ownedRows before (versionLocations c).1 (versionLocations c).2).filter codeRow = before.image.sections.rows.filter codeRow
  watchMap : MappedSpan c watch.address watch.size (field wr .offset)
  watchClear : ClearFor c ⟨field wr .offset,watch.size⟩
  gotMap : MappedSpan c (field gr .address) 8 got
  gotLane : ∀ i : Fin 8, numericPoint before
    ((sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
    (versionLocations c).1 (versionLocations c).2 (got+i.val) (some (got,(versionLocations c).1.address)) = true
  distinct : ri ≠ wi
  code : ∀ r ∈ before.image.sections.rows.filter codeRow,
    MappedSpan c (field r .address) (field r .fileSize) (field r .offset) ∧
    ClearFor c ⟨field r .offset,field r .fileSize⟩ ∧
    rx.address.val ≤ field r .address ∧
    field r .address+field r .fileSize ≤ rx.address.val+(rx.fileSize.val+requestedPoolSize before mode path)

private theorem window_of_points (w : ProgramSchedule src.size) (ps : List Program)
    (owner : mapped (segments ps) address width = .ok off) (noWrap : address+width ≤ 2^64)
    (fits : off+width ≤ src.size) (wanted : Bytes width)
    (point : ∀i : Fin width, wordAt src w (off+i.val) = wanted i) :
    window? src w ps address width off wanted = true := by
  simp only [window?,owner,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  exact ⟨⟨noWrap,fits,fits⟩,fun i => ⟨point i,point i⟩⟩

theorem WindowGeometry.profile {programs : List Program}
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (g : WindowGeometry c watch wr gr name) (act : ProgramAction c programs)
    (built : scheduleWithReuse true src before mode path = .ok w)
    (noWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    WindowProfile src w programs before.image.order (UInt64.ofNat (versionLocations c).1.address)
      before.image.sections.rows (ownedRows before (versionLocations c).1 (versionLocations c).2)
      before.image.sections.names watch wr gr name got := by
  have retained (a n o : Nat) (s : MappedSpan c a n o) (clear : ClearFor c ⟨o,n⟩) :
      window? src w programs a n o (fun i => src.byte (o+i.val)) = true := by
    apply window_of_points w _ (s.mapped c act noWrap) s.noWrap s.fits
    obtain ⟨same,actual,_,points⟩ := construct_span_frame c clear.fits clear.pht clear.scalars clear.dynamic clear.pool
    cases Except.ok.inj (actual.symm.trans built)
    exact fun i => (emit_wordAt src w (o+i.val)).symm.trans (points i)
  refine ⟨g.watchSelected,g.positive,g.gotSelected,g.gotPos,g.codeSelected,
    retained _ _ _ g.watchMap g.watchClear,?_,?_⟩
  · apply window_of_points w _ (g.gotMap.mapped c act noWrap) g.gotMap.noWrap g.gotMap.fits
    intro i
    have inside : got+i.val < src.size := by have := g.gotMap.fits; have := i.isLt; omega
    have read := byte_of_authority c built _ _ inside (source_point _ _ _ _ _ _ (g.gotLane i))
    change wordAt src w (got+i.val) = (scalar64 before.image.order).symm _ _ at read
    convert read using 2
    apply Fin.ext
    change i.val = ((got+i.val-got)%8)
    omega
  · apply List.all_eq_true.mpr
    intro r member
    obtain ⟨s,clear,lo,hi⟩ := g.code r member
    obtain ⟨p,selected,exec⟩ := exec_selected c act noWrap s g.distinct lo hi
    unfold SharedLoadGeometry.candidate at selected
    simp only [codeRow?,selected,exec,Bool.true_and]
    exact retained _ _ _ s clear
end ElfDenotation.TypedGapInsertion.ContextReads
