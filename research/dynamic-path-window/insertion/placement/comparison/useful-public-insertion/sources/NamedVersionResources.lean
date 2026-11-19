import VersionCaptureReplay
import SourceVersionWindow
import NamedRetainedSpan
import NamedPoolWindow
import NamedVersionSelectors
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open OwnerCatalogue VersionWindowReplay NamedSectionTable GapLoadGeometry

/-- Sufficient placement resources for copying an old interval through this named schedule. -/
structure ClearVersionWindow (fileSize phoff phCount : Nat) (post : List (Nat × Nat))
    (dynOff dynSize poolOff poolSize : Nat) (window : Versions.Window) : Prop where
  fits : window.offset+window.size ≤ fileSize
  pht : ApartSpan phoff (phCount*56) window.offset window.size
  scalars : ∀ pair ∈ post, ApartSpan pair.1 8 window.offset window.size
  dynamic : ApartSpan dynOff dynSize window.offset window.size
  pool : ApartSpan poolOff poolSize window.offset window.size

abbrev ClearFor (_c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (window : Versions.Window) :=
  ClearVersionWindow source.size before.image.header.phoff.val before.image.programs.length
    ((sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
    (rw.offset.val-sourceBacking true source before mode path rw relro wi li) (requestedDynamicSize before mode path)
    (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) window

private theorem clear_bytes
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true source before mode path = .ok writes)
    (w : Versions.Window) (clear : ClearFor c w) : BytesAgree source (writes.emit source) w.offset w.size := by
  obtain ⟨s,found,_,same⟩ := construct_span_frame c clear.fits clear.pht clear.scalars clear.dynamic clear.pool
  cases Except.ok.inj (found.symm.trans built)
  intro i lo hi
  have h : i-w.offset < w.size := by omega
  have eq := same ⟨i-w.offset,h⟩
  simpa only [Nat.add_sub_of_le lo] using eq

structure VersionSourceProfile
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (rule : Rule) (selection : Option FamilySelection) : Prop where
  clear : ∀ f, selection = some f → ClearFor c f.runtime ∧ ClearFor c f.sectionArea
  windows : ∀ f, selection = some f → ∃ width, f.runtime.size ≤ width ∧
    SourceVersionSpan before.image.programs rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) f.address f.runtime.offset width source.size
  sectionMap : ∀ f, selection = some f → rule.window = .mappedSection →
    sourceOffsets before.image.programs rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) f.address f.sectionArea.size = [f.sectionArea.offset] ∧
    f.address+f.sectionArea.size ≤ 2^64

theorem VersionSourceProfile.frames
    {c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps}
    (profile : VersionSourceProfile c rule selection) (built : scheduleWithReuse true source before mode path = .ok writes) :
    FamilyFrames source (writes.emit source) selection := by
  intro f eq
  obtain ⟨runtime,sect⟩ := profile.clear f eq
  exact ⟨clear_bytes c built _ runtime,clear_bytes c built _ sect⟩

theorem version_texts
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true source before mode path = .ok writes) :
    Texts source (writes.emit source) (poolOf before.image) ⟨rx.offset.val+rx.fileSize.val,requestedPoolSize before mode path⟩ := by
  apply text_rebase _ _ _ _
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp c.poolPrefixBounds).1
  · have h := PoolLoadMapping.pool_fits c
    simpa [ProgramSchedule.emit,eagerBuffer_eq] using h
  · exact copied_pool c writes built

theorem VersionSourceProfile.mapping
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (profile : VersionSourceProfile c rule selection)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx actual)
    (sizeEq : target.size = source.size)
    (f : FamilySelection) (eq : selection = some f) (_ : runtimeWindow source before.image.programs f.address = .ok f.runtime)
    (oldWindow : FamilyWindowRealized rule source before.image.programs (some f)) :
    ∃ area, runtimeWindow target actual f.address = .ok area ∧ area.offset = f.runtime.offset ∧
      f.runtime.size ≤ area.size ∧ FamilyWindowRealized rule target actual (some {f with runtime := area}) := by
  obtain ⟨width,grow,span⟩ := profile.windows f eq
  refine ⟨⟨f.runtime.offset,width⟩,runtimeWindow_source c shape sizeEq span,rfl,grow,?_⟩
  simp only [FamilyWindowRealized] at oldWindow ⊢
  cases policy : rule.window with
  | boundedFile => simpa only [policy,sizeEq] using oldWindow
  | mappedSection =>
    simp only [policy] at oldWindow
    obtain ⟨oldExtent,_,oldS,oldR⟩ := oldWindow
    obtain ⟨owners,noWrap⟩ := profile.sectionMap f eq policy
    obtain ⟨newExtent,read,off⟩ := map_source_span c shape sizeEq owners noWrap (profile.clear f eq).2.fits
    exact ⟨newExtent,read,off,off.trans (oldS.symm.trans oldR)⟩
end ElfDenotation.TypedGapInsertion
