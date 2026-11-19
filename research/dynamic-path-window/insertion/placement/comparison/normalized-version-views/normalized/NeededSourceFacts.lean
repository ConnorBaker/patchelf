import SharedRelativeChain
import WPSuccess
import JointOperationSpecification
set_option experimental.vcgen true
namespace ElfDenotation.NeededSourceFacts
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore Std.WP Lean.Order

/-- The SAME actual dynamic decoder reached by the source Boundary. -/
theorem source_payload (before : DirectBoundary.Boundary source) :
    SharedDynamicFormat.decode dynamicOwners source before.image.order before.image.programs = .ok before.image.dynamic := by
  have spec : Triple (SharedDocument.decode source) True
      (fun image => SharedDynamicFormat.decode dynamicOwners source image.order image.programs = .ok image.dynamic)
      (fun _ => True) := by
    vcgen [SharedDocument.decode] <;> assumption
  exact Except.of_eq_wp before.imageRead (fun result => match result with
    | .ok image => SharedDynamicFormat.decode dynamicOwners source image.order image.programs = .ok image.dynamic
    | .error _ => True) (spec.le_wp trivial)

theorem decodeEntry_grounded (observed : SharedDynamicFormat.decodeEntry source pool row = .ok entry) :
    entry.row = row ∧ (stringTag row.1.val = true → entry.text.isSome = true) := by
  have grounded := entry_sound observed
  refine ⟨grounded.1.symm,?_⟩
  intro tag
  have facts := grounded.2
  simp only [EntryObserved,← grounded.1,tag,↓reduceIte] at facts
  obtain ⟨text,same,_⟩ := facts
  simp [same]

theorem source_entries (before : DirectBoundary.Boundary source) :
    before.image.dynamic.rows.mapM (SharedDynamicFormat.decodeEntry source before.image.dynamic.pool) =
      .ok before.image.dynamic.entries :=
  (SharedDynamicFormat.decode_sound dynamicOwners (source_payload before)).2.2

theorem entries_grounded (before : DirectBoundary.Boundary source) :
    List.Forall₂ (fun row entry => entry.row = row ∧
      (stringTag entry.row.1.val = true → entry.text.isSome = true))
      before.image.dynamic.rows before.image.dynamic.entries := by
  apply (List.mapM_eq_ok_iff_forall₂.mp (source_entries before)).imp
  intro row entry observed
  have grounded := decodeEntry_grounded observed
  simpa only [grounded.1] using grounded

/-- Preserve the existing stronger actual CString observations, not only SomeText. -/
theorem source_observed (before : DirectBoundary.Boundary source) :
    before.image.dynamic.rows = before.image.dynamic.entries.map Entry.row ∧
    ∀ entry ∈ before.image.dynamic.entries,
      EntryObserved source before.image.dynamic.pool.offset before.image.dynamic.pool.size entry :=
  entries_sound (source_entries before)

theorem entry_rows (before : DirectBoundary.Boundary source) :
    before.image.dynamic.entries.map Entry.row = before.image.dynamic.rows :=
  (source_observed before).1.symm

theorem string_some (before : DirectBoundary.Boundary source) :
    ∀ entry ∈ before.image.dynamic.entries, stringTag entry.row.1.val = true → entry.text.isSome = true := by
  intro entry member selected
  have facts := (source_observed before).2 entry member
  simp only [EntryObserved,selected,↓reduceIte] at facts
  obtain ⟨text,same,_⟩ := facts
  simp [same]

theorem needed_some (before : DirectBoundary.Boundary source) (member : entry ∈ before.image.dynamic.entries)
    (tag : entry.row.1.val = 1) : entry.text.isSome = true :=
  string_some before entry member (by simp [stringTag,tag])

theorem needed_count (before : DirectBoundary.Boundary source) :
    (before.image.dynamic.entries.filter fun entry => entry.row.1.val == 1).length =
      (JointOperationSpecification.neededMeaning before.image).needed.length := by
  change _ = ((before.image.dynamic.entries.filter fun entry => entry.row.1.val == 1).filterMap Entry.text).length
  apply Eq.symm
  apply List.filterMap_length_eq_length.mpr
  intro entry member
  obtain ⟨member,selected⟩ := List.mem_filter.mp member
  exact needed_some before member (by simpa using selected)
end ElfDenotation.NeededSourceFacts

set_option experimental.vcgen true
namespace ElfDenotation.SharedDocument
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat
open LocalRoles.VersionNeed LocalRoles.VersionNeed.Reconstruction
open Std.WP Lean.Order
def NeedShape (need : Need) : Prop :=
  need.revision.toNat = 1 ∧ need.aux ≠ [] ∧ need.aux.length < 256^2

/-- The outer actual computation constructs a nonempty list on every success. -/
theorem walk_nonempty (step : Nat → Nat → Except String (α × Nat))
    (success : Versions.walk step offset remaining = .ok entries) : entries ≠ [] := by
  have spec : Std.WP.Triple (Versions.walk step offset remaining) True
      (fun result => result ≠ []) (fun _ => True) := by
    rw [Versions.walk.eq_1]
    vcgen
    all_goals aesop
  exact spec.post_of_ok trivial success

/-- Reuse the existing all-input adapter and actual relative-chain step law. -/
theorem walk_step_source (step : Nat → Nat → Except String (α × Nat))
    (success : Versions.walk step offset remaining = .ok entries) :
    ∀ entry ∈ entries, ∃ position room next, step position room = .ok (entry,next) := by
  have adapted : SharedRelativeChain.walk 16 step offset remaining = .ok entries := by
    simpa only [SharedRelativeChain.need_adapter] using success
  intro entry member
  obtain ⟨position,room,next,_,_,actual⟩ := SharedRelativeChain.steps adapted entry member
  exact ⟨position,room,next,actual⟩

theorem needStep_shape (success : Versions.needStep source order pool offset remaining = .ok (entry,next)) :
    entry.raw.revision.val = 1 ∧ entry.aux ≠ [] := by
  have rowVersion : ∀ position row, Versions.needDecl.read source order position = .ok row → row.1.val = 1 := by
    intro position row observed
    have accepted := RowDecl.read_accepts Versions.needDecl source order position row observed
    simpa [RowDecl.accepts,Versions.needDecl] using accepted
  have auxNonempty : ∀ position room auxiliaries,
      Versions.readAux source order pool position room = .ok auxiliaries → auxiliaries ≠ [] := by
    intro position room auxiliaries observed
    exact walk_nonempty _ observed
  have spec : Triple (Versions.needStep source order pool offset remaining) True
      (fun pair => pair.1.raw.revision.val = 1 ∧ pair.1.aux ≠ []) (fun _ => True) := by
    vcgen [Versions.needStep]
    all_goals simp_all [Versions.NeedRecord.raw]
    all_goals aesop
  exact spec.post_of_ok trivial success

theorem decode_shapes (observed : Versions.decode source order pool area count = .ok entries) :
    ∀ entry ∈ entries, NeedShape entry.meaning := by
  have facts : Versions.readNeeds source order pool area = .ok entries ∧ Versions.countsAgree entries = true := by
    have spec : Triple (Versions.decode source order pool area count) True
        (fun entries => Versions.readNeeds source order pool area = .ok entries ∧ Versions.countsAgree entries = true)
        (fun _ => True) := by
      vcgen [Versions.decode,require]
      simp_all only [Bool.and_eq_true]
    exact spec.post_of_ok trivial observed
  intro entry member
  obtain ⟨position,room,next,step⟩ := walk_step_source _ facts.1 entry member
  obtain ⟨revision,nonempty⟩ := needStep_shape step
  have counted := (List.all_eq_true.mp facts.2) entry member
  change decide (Except.ok entry.raw.count.val = (.ok entry.aux.length : Except String Nat)) = true at counted
  have sameCount : entry.raw.count.val = entry.aux.length := by simpa using counted
  have countFits : entry.aux.length < 256^2 := sameCount ▸ entry.raw.count.isLt
  refine ⟨?_,?_,?_⟩
  · simp [Versions.NeedRecord.meaning,revision]
  · intro empty
    exact nonempty (List.map_eq_nil_iff.mp empty)
  · simpa only [Versions.NeedRecord.meaning,List.length_map] using countFits

def VersionRead (source : Buffer) (image : Image) : Prop :=
  match image.versionSelection with
  | none => image.versions = []
  | some chosen => Versions.decodeBoth source image.order
      ⟨image.dynamic.pool.offset,image.dynamic.pool.size⟩ chosen.runtime
      ⟨image.dynamic.pool.offset,image.dynamic.pool.size⟩ chosen.sectionArea chosen.count = .ok image.versions

/-- Preserve the SAME actual source optional-family selection and its decoder result. -/
theorem source_version_read (before : DirectBoundary.Boundary source) : VersionRead source before.image := by
  have spec : Triple (SharedDocument.decode source) True (VersionRead source) (fun _ => True) := by
    vcgen [SharedDocument.decode]
    all_goals simp_all [VersionRead,Versions.decodeBoth]
  exact spec.post_of_ok trivial before.imageRead

theorem source_need_shapes (before : DirectBoundary.Boundary source) :
    ∀ need ∈ (JointOperationSpecification.neededMeaning before.image).versionNeeds, NeedShape need := by
  have captured := source_version_read before
  have shapes : ∀ entry ∈ before.image.versions, NeedShape entry.meaning := by
    cases picked : before.image.versionSelection with
    | none => simp only [VersionRead,picked] at captured; simp [captured]
    | some chosen =>
      simp only [VersionRead,picked] at captured
      have spec : Triple (Versions.decodeBoth source before.image.order
          ⟨before.image.dynamic.pool.offset,before.image.dynamic.pool.size⟩ chosen.runtime
          ⟨before.image.dynamic.pool.offset,before.image.dynamic.pool.size⟩ chosen.sectionArea chosen.count)
          True (fun entries => ∀ entry ∈ entries, NeedShape entry.meaning) (fun _ => True) := by
        vcgen [Versions.decodeBoth,Versions.decodeViews]
        exact decode_shapes (pool := ⟨before.image.dynamic.pool.offset,before.image.dynamic.pool.size⟩)
          (area := chosen.runtime) (count := chosen.count) (by assumption) _ (by assumption)
      exact spec.post_of_ok trivial captured
  intro need member
  change need ∈ before.image.versions.map Versions.NeedRecord.meaning at member
  obtain ⟨entry,contained,same⟩ := List.mem_map.mp member
  subst need
  exact shapes entry contained

end ElfDenotation.SharedDocument
