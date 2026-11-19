import EditorSelection
import SharedPoolReadback
import SectionRetainedFields
namespace ElfDenotation.SectionNamesTransport
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open SectionVersions UsefulConstruction

private theorem pool_facts (checked : checkPool source row = .ok ()) :
    field row .kind = 3 ∧ 0 < field row .fileSize ∧
    field row .offset+field row .fileSize ≤ source.size ∧
    field row .offset+field row .fileSize ≤ 2^64 ∧
    source.byte (field row .offset+field row .fileSize-1) = 0 := by
  have good : (field row .kind == 3 && 0 < field row .fileSize &&
      field row .offset+field row .fileSize ≤ source.size &&
      field row .offset+field row .fileSize ≤ 2^64 &&
      source.byte (field row .offset+field row .fileSize-1) == 0) = true := by
    by_contra bad
    simp [checkPool,require,bad] at checked
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using good

/-- The actual names reader transports with source-selected pool geometry and bytes.
The full copied window includes both all first-NUL supports and the required last NUL. -/
theorem readNames_transport (table : Table source order h) (target : Buffer)
    (rows : List Section) (pool : Section)
    (growth : source.size ≤ target.size)
    (count : rows.length = table.rows.length)
    (names : ∀ i (hi : i < rows.length) (hj : i < table.rows.length),
      field rows[i] .name = field table.rows[i] .name)
    (selected : rows[h.shstrndx.val]? = some pool)
    (kind : field pool .kind = field table.namesPool .kind)
    (offset : field pool .offset = field table.namesPool .offset)
    (size : field pool .fileSize = field table.namesPool .fileSize)
    (copied : ∀ i : Fin (field table.namesPool .fileSize),
      target.byte (field table.namesPool .offset+i.val) =
        source.byte (field table.namesPool .offset+i.val)) :
    readNames target rows h.shstrndx.val = .ok (pool,table.names) := by
  have facts := pool_facts (Editor.table_names_pool table).2
  have fits : field table.namesPool .offset+field table.namesPool .fileSize ≤ target.size := by omega
  have terminal := copied ⟨field table.namesPool .fileSize-1,by omega⟩
  have arithmetic : field table.namesPool .offset+(field table.namesPool .fileSize-1) =
      field table.namesPool .offset+field table.namesPool .fileSize-1 := by omega
  simp only [arithmetic] at terminal
  have terminalEq := terminal.trans facts.2.2.2.2
  have checked : checkPool target pool = .ok () := by
    simp [checkPool,require,kind,offset,size,facts.1,facts.2.1,fits,facts.2.2.2.1,terminalEq,
      Pure.pure,Except.pure]
  have texts : (rows.mapM fun row => readText target (field pool .offset)
      (field pool .fileSize) (field row .name)) = .ok table.names := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨by rw [Editor.table_name_count,count],?_⟩
    intro i hi hj
    have oldBound : i < table.rows.length := by simpa [count] using hi
    have old := Editor.table_name_observed table i oldBound hj
    simp only [List.get_eq_getElem]
    rw [names i (by simpa using hi) oldBound,offset,size]
    exact readText_shift source target _ _ _ _ _ _ old (by rfl) fits copied
  simp [readNames,selected,checked,texts,Bind.bind,Except.bind,Pure.pure,Except.pure]
/-- The named source table is obtained from the actual source document, not a supplied parser context. -/
theorem source_table (before : DirectBoundary.Boundary source) :
    ∃ table : Table source before.image.order before.image.header,
      readTable source before.image.order before.image.header = .ok table ∧
      table.rows = before.image.sections.rows ∧ table.names = before.image.sections.names := by
  have seen := (source_row_stages before).2.2
  unfold SharedSectionFormat.decodeOwnedWith at seen
  cases parsed : readTable source before.image.order before.image.header with
  | error e => simp [parsed,Bind.bind,Except.bind] at seen
  | ok table =>
    cases bound : SharedSectionFormat.ownedBindings SharedDocument.sectionOwners source
        table.rows table.names before.image.dynamic.pool.address before.image.dynamic.pool.offset
        before.image.dynamic.pool.size with
    | error e => simp [parsed,bound,Bind.bind,Except.bind] at seen
    | ok bindings =>
      have equal : (⟨table.rows,table.names,bindings,before.image.header.shstrndx.val⟩ :
          SharedSectionFormat.Payload) = before.image.sections := by
        simpa [parsed,bound,Bind.bind,Except.bind,Pure.pure,Except.pure] using seen
      exact ⟨table,rfl,congrArg SharedSectionFormat.Payload.rows equal,
        congrArg SharedSectionFormat.Payload.names equal⟩
/-- Both actual named-selection policies retain the ordinal and select its actual target row. -/
theorem named_selection (count : rows.length = oldRows.length)
    (observed : Editor.selectNamed policy oldRows names wanted = .ok selected) :
    ∃ row, rows[selected.index]? = some row ∧
      Editor.selectNamed policy rows names wanted = .ok ⟨selected.index,row⟩ := by
  have facts := Editor.selection_policy observed
  obtain ⟨oldBound,_⟩ := List.getElem?_eq_some_iff.mp facts.1
  have bound : selected.index < rows.length := by omega
  refine ⟨rows[selected.index],by simp,?_⟩
  have same : Editor.namedIndices rows names wanted = Editor.namedIndices oldRows names wanted := by
    simp only [Editor.namedIndices,count]
  rcases facts.2 with ⟨rfl,tail,indices⟩ | ⟨rfl,indices⟩
  · simp [Editor.selectNamed,same,indices,bound]
  · simp [Editor.selectNamed,same,indices,bound]
end ElfDenotation.SectionNamesTransport


