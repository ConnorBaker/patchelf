import NamedFamilySelection
import VersionMeaningReplay
import NeededSourceFacts
namespace ElfDenotation.VersionWindowReplay
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedFormat LocalRoles OwnerCatalogue NamedSectionTable
open SelectedVersionDefinitions (Capture)

abbrev poolOf (i : SharedDocument.Image) : Versions.Window := ⟨i.dynamic.pool.offset,i.dynamic.pool.size⟩

def FamilyFrames (s t : Buffer) (selected : Option FamilySelection) :=
  ∀ f, selected = some f → BytesAgree s t f.runtime.offset f.runtime.size ∧
    BytesAgree s t f.sectionArea.offset f.sectionArea.size

theorem need_read (before : DirectBoundary.Boundary source) (target : Buffer) (newPool : Versions.Window)
    (targetSelection : Option FamilySelection) (selected : FamilyGrows before.image.versionSelection targetSelection)
    (growth : source.size ≤ target.size) (text : Texts source target (poolOf before.image) newPool)
    (frames : FamilyFrames source target before.image.versionSelection) :
    (match targetSelection with
    | none => Except.ok []
    | some s => Versions.decodeBoth target before.image.order newPool s.runtime newPool s.sectionArea s.count) =
      .ok before.image.versions := by
  have observed := SharedDocument.source_version_read before
  cases h : before.image.versionSelection with
  | none =>
    simp only [SharedDocument.VersionRead,h] at observed
    simp only [FamilyGrows,h] at selected
    rw [selected,observed]
  | some f =>
    simp only [SharedDocument.VersionRead,h] at observed
    simp only [FamilyGrows,h] at selected
    obtain ⟨area,rfl,off,len⟩ := selected
    obtain ⟨rawR,rawS⟩ := frames f h
    exact need_both _ _ _ _ _ _ _ _ _ _ growth text rawR off len rawS rfl (Nat.le_refl _) observed

abbrev defFamily (source : Buffer) (image : SharedDocument.Image) :=
  selectFamily definition source image.programs image.dynamic.rows image.sections.rows image.sections.names
    image.dynamic.pool.address image.dynamic.pool.offset image.dynamic.pool.size

abbrev defView (s : FamilySelection) : SelectedVersionDefinitions.Selection :=
  ⟨s.sectionIndex,s.poolIndex,s.address,s.count,s.runtime,s.sectionArea⟩

theorem source_def_family (before : DirectBoundary.Boundary source) :
    ∃ selected, defFamily source before.image = .ok selected ∧
      before.definitionCapture.selection = selected.map defView := by
  have observed := before.definitionCapture.selectionRead
  change (do let f ← defFamily source before.image; pure (f.map defView)) = .ok _ at observed
  cases h : defFamily source before.image with
  | error msg => simp [h,Bind.bind,Except.bind] at observed
  | ok f => exact ⟨f,rfl,(by simpa only [h,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] using observed.symm)⟩

theorem definition_capture (before : DirectBoundary.Boundary source) (target : Buffer)
    (image : SharedDocument.Image) (old fresh : Option FamilySelection)
    (oldView : before.definitionCapture.selection = old.map defView)
    (targetRead : defFamily target image = .ok fresh) (selected : FamilyGrows old fresh)
    (order : image.order = before.image.order) (growth : source.size ≤ target.size)
    (text : Texts source target (poolOf before.image) (poolOf image)) (frames : FamilyFrames source target old) :
    ∃ actual, SelectedVersionDefinitions.capture target image = .ok actual ∧
      actual.selection = fresh.map defView ∧ actual.runtime = before.definitionCapture.runtime ∧
      actual.sectionRows = before.definitionCapture.sectionRows := by
  have selectionRead : SelectedVersionDefinitions.select target image = .ok (fresh.map defView) := by
    change (do let f ← defFamily target image; pure (f.map defView)) = _
    rw [targetRead]
    rfl
  generalize capEq : before.definitionCapture = cap at oldView ⊢
  rcases cap with ⟨oldSel,runtime,sections,oldSelect,rt,se,coherent⟩
  dsimp only at oldView ⊢
  subst oldSel
  cases old with
  | none =>
    change fresh = none at selected
    subst fresh
    exact SelectedVersionDefinitions.capture_realizes
      (⟨none,runtime,sections,selectionRead,rt,se,coherent⟩ : Capture target image)
  | some f =>
    obtain ⟨area,rfl,off,len⟩ := selected
    obtain ⟨rawR,rawS⟩ := frames f rfl
    cases area with | mk offset size =>
      dsimp only at off len
      subst offset
      exact SelectedVersionDefinitions.capture_realizes
        (⟨some (defView {f with runtime := ⟨f.runtime.offset,size⟩}),runtime,sections,selectionRead,
          by change SelectedVersionDefinitions.decode target image.order (poolOf image) ⟨f.runtime.offset,size⟩ f.count = .ok runtime; rw [order]; exact def_decode growth text rawR len (x := runtime) rt,
          by change SelectedVersionDefinitions.decode target image.order (poolOf image) f.sectionArea f.count = .ok sections; rw [order]; exact def_decode growth text rawS (Nat.le_refl _) (x := sections) se,coherent⟩ : Capture target image)
end ElfDenotation.VersionWindowReplay
