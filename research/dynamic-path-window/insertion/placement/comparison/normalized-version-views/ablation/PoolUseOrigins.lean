import PathStorage
import Std.WP
set_option experimental.vcgen true
namespace ElfDenotation.PoolUseOrigins
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat
open Std.WP Lean.Order
private theorem walk_forall {α : Type} {P : α → Prop}
    {step : Nat → Nat → Except String (α × Nat)} {entries : List α} (observed : SharedRelativeChain.walk minimum step offset remaining = .ok entries)
    (property : ∀ position room entry next, step position room = .ok (entry,next) → P entry) :
    ∀ entry ∈ entries, P entry := by
  intro entry member
  obtain ⟨position,room,next,_,_,actual⟩ := SharedRelativeChain.steps observed entry member
  exact property position room entry next actual
private theorem of_success {α : Type} {action : Except String α} {value : α} {P : α → Prop} (observed : action = Except.ok value)
    (spec : Triple action True P (fun _ : String => True)) : P value :=
  Except.of_eq_wp observed (fun result => match result with | .ok value => P value | .error _ => True)
    (spec.le_wp trivial)
def NeedAuxText (source : Buffer) (pool : Versions.Window) (entry : Versions.AuxRecord) : Prop :=
  readText source pool.offset pool.size entry.residual.2.2.2.1.val = .ok entry.label
def NeedTexts (source : Buffer) (pool : Versions.Window) (entry : Versions.NeedRecord) : Prop :=
  readText source pool.offset pool.size entry.residual.2.2.1.val = .ok entry.filename ∧
    ∀ aux ∈ entry.aux, NeedAuxText source pool aux
private theorem need_aux_step
    (observed : Versions.auxStep source order pool offset room = .ok (entry,next)) :
    NeedAuxText source pool entry := by
  change (do
    let row ← Versions.auxDecl.read source order offset
    let label ← readText source pool.offset pool.size row.2.2.2.1.val
    return ((⟨offset,row,label⟩ : Versions.AuxRecord),row.2.2.2.2.1.val)) = _ at observed
  apply of_success (P := fun pair => NeedAuxText source pool pair.1) observed
  vcgen
  simp_all [NeedAuxText]
private theorem need_aux (observed : Versions.readAux source order pool offset room = .ok entries) :
    ∀ entry ∈ entries, NeedAuxText source pool entry := by
  rw [Versions.readAux,← SharedRelativeChain.need_adapter] at observed
  exact walk_forall observed (fun _ _ _ _ => need_aux_step)
private theorem need_step
    (observed : Versions.needStep source order pool offset room = .ok (entry,next)) :
    NeedTexts source pool entry := by
  unfold Versions.needStep at observed
  apply of_success (P := fun pair => NeedTexts source pool pair.1) observed
  vcgen
  simp_all [NeedTexts,Versions.needRef,Versions.needDecl,RowDecl.references,referenceValue]
  exact need_aux (by assumption)
theorem need_decode (observed : Versions.decode source order pool area count = .ok entries) :
    ∀ entry ∈ entries, NeedTexts source pool entry := by
  apply of_success (P := fun entries => ∀ entry ∈ entries, NeedTexts source pool entry) observed
  vcgen [Versions.decode]
  rename_i original walked token checked entry member
  have actual : SharedRelativeChain.walk 16 (Versions.needStep source order pool) area.offset area.size =
      .ok entries := by simpa only [SharedRelativeChain.need_adapter,Versions.readNeeds] using walked
  exact walk_forall actual (fun _ _ _ _ => need_step) entry member
theorem need_decodeBoth
    (observed : Versions.decodeBoth source order pool area sectionPool sectionArea count = .ok entries) :
    ∀ entry ∈ entries, NeedTexts source pool entry := by
  apply of_success (P := fun entries => ∀ entry ∈ entries, NeedTexts source pool entry) observed
  vcgen [Versions.decodeBoth,Versions.decodeViews]
  exact need_decode (pool := pool) (area := area) (count := count) (by assumption) _ (by assumption)
def DefTexts (source : Buffer) (pool : Versions.Window)
    (entry : SelectedVersionDefinitions.Definition) : Prop :=
  ∀ aux ∈ entry.auxiliaries, readText source pool.offset pool.size aux.residual.1.val = .ok aux.text
private theorem def_aux_step
    (observed : SelectedVersionDefinitions.auxStep source order pool offset room = .ok (entry,next)) :
    readText source pool.offset pool.size entry.residual.1.val = .ok entry.text := by
  apply of_success (P := fun pair => readText source pool.offset pool.size pair.1.residual.1.val =
    .ok pair.1.text) observed
  vcgen [SelectedVersionDefinitions.auxStep]
  simp_all
private theorem def_step
    (observed : SelectedVersionDefinitions.definitionStep source order pool offset room = .ok (entry,next)) :
    DefTexts source pool entry := by
  apply of_success (P := fun pair => DefTexts source pool pair.1) observed
  vcgen [SelectedVersionDefinitions.definitionStep]
  exact walk_forall (by assumption) (fun _ _ _ _ => def_aux_step)
theorem def_decode (observed : SelectedVersionDefinitions.decode source order pool area count = .ok entries) :
    ∀ entry ∈ entries, DefTexts source pool entry := by
  apply of_success (P := fun entries => ∀ entry ∈ entries, DefTexts source pool entry) observed
  vcgen [SelectedVersionDefinitions.decode]
  rename_i original walked token checked entry member
  exact walk_forall walked (fun _ _ _ _ => def_step) entry member
def SectionTexts (source : Buffer) (sections : SharedSectionFormat.Payload) : Prop :=
  ∀ pool, sections.rows[sections.shstrIndex]? = some pool →
    List.Forall₂ (fun row text => readText source (SectionVersions.field pool .offset)
      (SectionVersions.field pool .fileSize) (SectionVersions.field row .name) = .ok text)
      sections.rows sections.names
private theorem names_texts (observed : SectionVersions.readNames source rows index = .ok result) :
    rows[index]? = some result.1 ∧ List.Forall₂ (fun row text => readText source
      (SectionVersions.field result.1 .offset) (SectionVersions.field result.1 .fileSize)
      (SectionVersions.field row .name) = .ok text) rows result.2 := by
  apply of_success (P := fun result => rows[index]? = some result.1 ∧ List.Forall₂
    (fun row text => readText source (SectionVersions.field result.1 .offset)
      (SectionVersions.field result.1 .fileSize) (SectionVersions.field row .name) = .ok text)
    rows result.2) observed
  vcgen [SectionVersions.readNames]
  · assumption
  · exact List.mapM_eq_ok_iff_forall₂.mp (by assumption)
private theorem sections_texts
    (observed : SharedSectionFormat.decodeOwnedWith registry source order h address offset size = .ok sections) :
    SectionTexts source sections := by
  apply of_success (P := SectionTexts source) observed
  vcgen [SharedSectionFormat.decodeOwnedWith]
  intro pool selected
  have facts := names_texts table.namesObserved
  have same : pool = table.namesPool := Option.some.inj (selected.symm.trans facts.1)
  simpa only [same] using facts.2
private def ImageTexts (source : Buffer) (image : SharedDocument.Image) : Prop :=
  (∀ entry ∈ image.dynamic.entries, EntryObserved source image.dynamic.pool.offset image.dynamic.pool.size entry) ∧
  (∀ entry ∈ image.needSupports, NeedTexts source ⟨image.dynamic.pool.offset,image.dynamic.pool.size⟩ entry) ∧
  SectionTexts source image.sections
private theorem image_texts (observed : SharedDocument.decode source = .ok image) : ImageTexts source image := by
  apply of_success (P := ImageTexts source) observed
  vcgen [SharedDocument.decode,Versions.decodeViews]
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first
    | exact (entries_sound (SharedDynamicFormat.decode_sound (config := SharedDocument.dynamicOwners)
        (by assumption)).2.2).2
    | exact sections_texts (by assumption)
    | solve | simp [SharedDocument.Image.needSupports]
    | intro entry member
      rcases List.mem_append.mp member with h | h
      · exact need_decode (by assumption) _ h
      · exact need_decode (by assumption) _ h
def Origin (source : Buffer) (use : PathStorage.Use) : Prop :=
  ((cstringAt use.1.1 use.1.2.1 use.1.2.2).run source).value = .ok use.2.val
private theorem entries_origins {pool : SharedDynamicFormat.PoolData} {entries : List Entry} (facts : ∀ e ∈ entries, EntryObserved source pool.offset pool.size e) :
    ∀ u ∈ entries.filterMap (fun e => if SharedDocument.pathTag e.row.1.val then none else
      e.text.map fun text => ((pool.offset,pool.size,e.row.2.1.val),text)), Origin source u := by
  intro u member
  obtain ⟨entry,member,selected⟩ := List.mem_filterMap.mp member
  have grounded := facts entry member
  split at selected
  · simp at selected
  · cases textEq : entry.text with
    | none => simp [textEq] at selected
    | some text =>
      simp only [textEq,Option.map_some,Option.some.injEq] at selected
      subst u
      by_cases tag : stringTag entry.row.1.val
      · simp only [EntryObserved,tag,↓reduceIte] at grounded
        obtain ⟨actual,same,read⟩ := grounded
        have textSame : actual = text := by simpa [textEq] using same.symm
        simpa only [Origin,textSame] using read
      · simp [EntryObserved,tag,textEq] at grounded
private theorem capture_defs (captured : SelectedVersionDefinitions.Capture source image) :
    (∀ d ∈ captured.runtime, DefTexts source ⟨image.dynamic.pool.offset,image.dynamic.pool.size⟩ d) ∧
    (∀ d ∈ captured.sectionRows, DefTexts source ⟨image.dynamic.pool.offset,image.dynamic.pool.size⟩ d) := by
  rcases captured with ⟨selection,runtime,sectionRows,selectionRead,runtimeRead,sectionRead,coherent⟩
  cases selection with
  | none => simp_all
  | some selected => exact ⟨def_decode runtimeRead,def_decode sectionRead⟩
private theorem view_texts (before : DirectBoundary.Boundary source) (observed : DynamicView.readCaptured before = .ok view) :
    ∀ entry ∈ view.entries, EntryObserved source view.pool.offset view.pool.size entry := by
  apply of_success (P := fun view => ∀ entry ∈ view.entries,
    EntryObserved source view.pool.offset view.pool.size entry) observed
  vcgen [DynamicView.readCaptured,DynamicView.readRows]
  exact (entries_sound (by assumption)).2 _ (by assumption)
/-- Every occurrence in the actual cleanup inventory has its SAME actual source CString query. -/
theorem referenceData_origins (before : DirectBoundary.Boundary source)
    (observed : DynamicView.readCaptured before = .ok view) :
    ∀ u ∈ PathStorage.referenceData before view, Origin source u := by
  have image := image_texts before.imageRead
  have defs := capture_defs before.definitionCapture
  unfold PathStorage.referenceData
  simp only [List.mem_append]
  intro u member
  rcases member with (((((runtime | sectionView) | symbol) | need) | definition) | definitionSection) | names
  · exact entries_origins (pool := before.image.dynamic.pool) image.1 u runtime
  · exact entries_origins (pool := view.pool) (view_texts before observed) u sectionView
  · obtain ⟨cell,member,rfl⟩ := List.mem_map.mp symbol
    obtain ⟨i,bound,rfl⟩ := List.getElem_of_mem member
    exact (SymbolObservation.readCell_observed (SelectedSymbols.cell_observed before.symbolCellsRead ⟨i,bound⟩)).2
  · obtain ⟨record,member,which⟩ := List.mem_flatMap.mp need
    rcases List.mem_cons.mp which with same | aux
    · subst u
      exact readText_observed (image.2.1 record (List.mem_append_left _ member)).1
    · obtain ⟨item,itemMember,same⟩ := List.mem_map.mp aux
      subst u
      exact readText_observed ((image.2.1 record (List.mem_append_left _ member)).2 item itemMember)
  · obtain ⟨record,member,mapped⟩ := List.mem_flatMap.mp definition
    obtain ⟨item,itemMember,same⟩ := List.mem_map.mp mapped
    subst u
    exact readText_observed (defs.1 record member item itemMember)
  · obtain ⟨record,member,mapped⟩ := List.mem_flatMap.mp definitionSection
    obtain ⟨item,itemMember,same⟩ := List.mem_map.mp mapped
    subst u
    exact readText_observed (defs.2 record member item itemMember)
  · obtain ⟨pool,poolMember,mapped⟩ := List.mem_flatMap.mp names
    obtain ⟨pair,pairMember,same⟩ := List.mem_map.mp mapped
    subst u
    exact readText_observed (List.forall₂_zip (image.2.2 pool (by simpa using poolMember)) pairMember)
end ElfDenotation.PoolUseOrigins
