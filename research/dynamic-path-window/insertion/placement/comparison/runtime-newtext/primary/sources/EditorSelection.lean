import SectionVersionView
namespace ElfDenotation.SectionVersions.Editor
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
inductive Policy where | first | unique deriving DecidableEq

def namedIndices (rows : List Section) (names : List RoleCore.Text) (wanted : List UInt8) : List Nat :=
  (List.range rows.length).filter fun i => i != 0 && (names[i]?.map fun name => name.val == wanted).getD false

structure Selection where
  index : Nat
  row : Section

def selectNamed (policy : Policy) (rows : List Section) (names : List RoleCore.Text)
    (wanted : List UInt8) : Except String Selection :=
  match policy,namedIndices rows names wanted with
  | .first,index::_ | .unique,[index] =>
    match rows[index]? with
    | some row => .ok ⟨index,row⟩
    | none => .error "named section index outside actual table"
  | _,_ => .error "missing or ambiguous named section under selected policy"

theorem selection_policy {policy : Policy} {rows : List Section} {names : List RoleCore.Text}
    {wanted : List UInt8} {selected : Selection} (observed : selectNamed policy rows names wanted = .ok selected) :
    rows[selected.index]? = some selected.row ∧
      ((policy = .first ∧ ∃ tail,namedIndices rows names wanted = selected.index::tail) ∨
       (policy = .unique ∧ namedIndices rows names wanted = [selected.index])) := by
  cases policy <;> unfold selectNamed at observed <;> repeat' split at observed
  all_goals cases observed
  all_goals simp_all

theorem selection_sound {policy : Policy} {rows : List Section} {names : List RoleCore.Text}
    {wanted : List UInt8} {selected : Selection} (observed : selectNamed policy rows names wanted = .ok selected) :
    rows[selected.index]? = some selected.row ∧ selected.index ≠ 0 ∧
      ∃ name,names[selected.index]? = some name ∧ name.val = wanted := by
  obtain ⟨row,choice⟩ := selection_policy observed
  have member : selected.index ∈ namedIndices rows names wanted := by
    rcases choice with ⟨_,tail,equal⟩ | ⟨_,equal⟩ <;> simp [equal]
  have facts := (List.mem_filter.mp member).2
  simp only [Bool.and_eq_true,bne_iff_ne] at facts
  refine ⟨row,facts.1,?_⟩
  cases found : names[selected.index]? with
  | none => simp [found] at facts
  | some name => exact ⟨name,rfl,by simpa [found] using facts.2⟩

private theorem table_row_relation (table : Table source order h) :
    List.Forall₂ (fun i row => ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)).run source).value = .ok row)
      (List.range h.shnum.val) table.rows := by
  have observed := table.rowsObserved
  unfold readSections at observed
  simp only [Bind.bind,Except.bind] at observed
  split at observed
  · cases observed
  · exact List.mapM_eq_ok_iff_forall₂.mp observed

theorem table_row_count (table : Table source order h) : table.rows.length = h.shnum.val := by
  simpa using (table_row_relation table).length_eq.symm

theorem table_row_observed (table : Table source order h) (i : Nat) (inside : i < table.rows.length) :
    ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)).run source).value = .ok table.rows[i] := by
  have result := (table_row_relation table).get (i := i) (by simpa [table_row_count] using inside) inside
  simpa using result

private theorem table_name_facts (table : Table source order h) :
    table.rows[h.shstrndx.val]? = some table.namesPool ∧ checkPool source table.namesPool = .ok () ∧
    List.Forall₂ (fun row name => RoleCore.readText source (field table.namesPool .offset)
      (field table.namesPool .fileSize) (field row .name) = .ok name) table.rows table.names := by
  have observed := table.namesObserved
  unfold readNames at observed
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at observed
  split at observed
  · rename_i pool selected
    cases checked : checkPool source pool with
    | error error => simp [checked] at observed
    | ok checkedValue =>
      cases checkedValue
      simp only [checked] at observed
      split at observed
      · cases observed
      · rename_i names actual
        cases observed
        exact ⟨selected,checked,List.mapM_eq_ok_iff_forall₂.mp actual⟩
  · cases observed

theorem table_names_pool (table : Table source order h) :
    table.rows[h.shstrndx.val]? = some table.namesPool ∧ checkPool source table.namesPool = .ok () :=
  ⟨(table_name_facts table).1,(table_name_facts table).2.1⟩

theorem table_name_count (table : Table source order h) : table.names.length = table.rows.length :=
  (table_name_facts table).2.2.length_eq.symm

theorem table_name_observed (table : Table source order h) (i : Nat) (rowBound : i < table.rows.length)
    (nameBound : i < table.names.length) :
    RoleCore.readText source (field table.namesPool .offset) (field table.namesPool .fileSize)
      (field table.rows[i] .name) = .ok table.names[i] := by
  simpa using (table_name_facts table).2.2.get rowBound nameBound

/-- Selection is grounded in the actual header row and actual name-pool bytes. -/
theorem selected_readback (table : Table source order h) {policy : Policy} {wanted : List UInt8}
    {selected : Selection} (observed : selectNamed policy table.rows table.names wanted = .ok selected) :
    ∃ name : RoleCore.Text,name.val = wanted ∧
      ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+selected.index*64)).run source).value = .ok selected.row ∧
      RoleCore.readText source (field table.namesPool .offset) (field table.namesPool .fileSize)
        (field selected.row .name) = .ok name := by
  obtain ⟨row,_,name,found,text⟩ := selection_sound observed
  obtain ⟨rowBound,rowEqual⟩ := List.getElem?_eq_some_iff.mp row
  obtain ⟨nameBound,nameEqual⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨name,text,?_,?_⟩
  · simpa only [rowEqual] using table_row_observed table selected.index rowBound
  · simpa only [rowEqual,nameEqual] using table_name_observed table selected.index rowBound nameBound

#print axioms selected_readback

#print axioms selection_sound
#print axioms table_row_count
#print axioms table_row_observed
#print axioms table_names_pool
#print axioms table_name_count
#print axioms table_name_observed
end ElfDenotation.SectionVersions.Editor
