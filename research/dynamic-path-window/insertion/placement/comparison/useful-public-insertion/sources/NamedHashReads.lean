import NamedHashResources
import RetainedHashReadback
import SourceMappedBounds
import PathDynamicLaws
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction UsefulSuccess GapInsertion VersionWindowReplay

private theorem clear_read
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (clear : ClearFor c ⟨offset,width⟩) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (observed : ((GrowRead.readSpan (⟨offset⟩ : Span width)).run source).value = .ok raw) :
    ((GrowRead.readSpan (⟨offset⟩ : Span width)).run (w.emit source)).value = .ok raw := by
  obtain ⟨s,hs,_,bytes⟩ := construct_span_frame c clear.fits clear.pht clear.scalars clear.dynamic clear.pool
  cases Except.ok.inj (hs.symm.trans scheduled)
  have fits : (⟨offset⟩ : Span width).Fits source := clear.fits
  have fits' : (⟨offset⟩ : Span width).Fits (w.emit source) := by simpa [Span.Fits,ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq] using clear.fits
  have same : (fun i : Fin width => (w.emit source).byte (offset+i.val)) =
      (fun i : Fin width => source.byte (offset+i.val)) := funext bytes
  simpa only [GrowRead.readSpan,fits,fits',ite_true,same] using observed

theorem named_hash_reads
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (resource : HashResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (image : Image) (order : image.order = before.image.order)
    (shape : List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx image.programs)
    (facts : PreparedPathMeaning before desired edited)
    (comp : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (rows : image.dynamic.rows = comp.entries.map Entry.row) :
    SelectedHash.readSysV before.hash.symbols.length (w.emit source) image = .ok before.hash.sysv ∧
    SelectedHash.readGNU before.hash.symbols.length (w.emit source) image = .ok before.hash.gnu := by
  obtain ⟨hashes,hashesRead,clear⟩ := resource.spans
  have spans : ∀ offset width, (offset,width) ∈ hashes → ∀ raw,
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run source).value = .ok raw →
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run (w.emit source)).value = .ok raw :=
    fun offset width member raw observed => clear_read c (clear offset width member) w scheduled observed
  have mapping (tag address width offset) (query :
      (tag = 4 ∧ SysVQuery source before width) ∨ (tag = 0x6ffffef5 ∧ GNUQuery source before width))
      (selected : selector before.image.dynamic.rows tag = .ok (some address))
      (old : mapped (segments before.image.programs) address width = .ok offset) :
      mapped (segments image.programs) address width = .ok offset := by
    have bounds := source_mapped_bounds before old
    obtain ⟨extent,fresh,atOffset⟩ := map_source_span c shape (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq] : (w.emit source).size = source.size)
      (resource.mappings tag address width offset query selected old) bounds.1 bounds.2
    obtain ⟨pos,len⟩ := mapExtent_fields fresh
    simpa only [pos,len,atOffset] using extent.mapping
  have sel (k : Nat) (k1 : k ≠ 15 ∧ k ≠ 29) (k2 : k ≠ 5 ∧ k ≠ 10) :
      selector image.dynamic.rows k = selector before.image.dynamic.rows k := by
    rw [rows,PathDynamicLaws.rendered_retained_selector facts comp _ k1 k2]
  have count : before.hash.symbols.length = before.hashCapture.cells.length := by
    simp only [before.hashSymbols,List.length_map,DirectBoundary.Boundary.symbolCells]
  have oldSv : SelectedHash.readSysV before.hash.symbols.length source before.image = .ok before.hash.sysv := by
    rw [count]
    exact before.hashCapture.sysvRead
  have oldGn : SelectedHash.readGNU before.hash.symbols.length source before.image = .ok before.hash.gnu := by
    rw [count]
    exact before.hashCapture.gnuRead
  constructor
  · exact hash_sysv_replay before hashesRead (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]) order (sel 4 (by decide) (by decide))
      (fun a width off query => mapping 4 a width off (Or.inl ⟨rfl,query⟩)) spans rfl oldSv
  · exact hash_gnu_replay before hashesRead (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]) order (sel 0x6ffffef5 (by decide) (by decide))
      (fun a width off query => mapping 0x6ffffef5 a width off (Or.inr ⟨rfl,query⟩)) spans rfl oldGn
end ElfDenotation.TypedGapInsertion
