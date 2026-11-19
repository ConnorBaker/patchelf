import RootReadbackLaws
namespace ElfDenotation.ScheduleAudit.FinalWriter
open Growth Growth.FormatSpec SharedDocument ScheduleMaterialization ScalarDescriptionProbe

def valueAt (write : Assignment n) (index : Fin n) : Option UInt8 :=
  if h : write.field.offset ≤ index.val ∧ index.val < write.field.offset+write.width then
    some (write.value ⟨index.val-write.field.offset,by omega⟩) else none

def lastWrite (writes : List (Assignment n)) (index : Fin n) : Option UInt8 :=
  writes.findSomeRev? (fun write => valueAt write index)

theorem apply_valueAt (write : Assignment n) (initial : Bytes n) (index : Fin n) :
    write.apply initial index = (valueAt write index).getD (initial index) := by
  unfold Assignment.apply Field.putBytes valueAt
  split <;> rfl

theorem apply_last (writes : List (Assignment n)) (initial : Bytes n) (index : Fin n) :
    applyAssignments writes initial index = (lastWrite writes index).getD (initial index) := by
  induction writes generalizing initial with
  | nil => rfl
  | cons write rest ih =>
    rw [applyAssignments,ih,apply_valueAt]
    cases h : valueAt write index <;> simp [lastWrite, h]

/-- Only the final covering body write constrains a header byte. -/
def Compatible (selected : Assignment n) (body : List (Assignment n)) : Prop :=
  ∀ j, (lastWrite body (selected.field.index j)).getD (selected.value j) = selected.value j

def compatible? (selected : Assignment n) (body : List (Assignment n)) : Bool :=
  (List.finRange selected.width).all fun j =>
    (lastWrite body (selected.field.index j)).getD (selected.value j) == selected.value j

theorem compatible?_iff : compatible? selected body = true ↔ Compatible selected body := by
  simp [compatible?,Compatible,List.all_eq_true]

/-- Necessary and sufficient overlap condition, independent of initial bytes. -/
theorem readback_iff (selected : Assignment n) (body : List (Assignment n)) (initial : Bytes n)
    (known : selected.field.getBytes initial = selected.value) :
    selected.field.getBytes (applyAssignments body initial) = selected.value ↔ Compatible selected body := by
  simp only [funext_iff,Field.getBytes,apply_last] at known ⊢
  simp only [known,Compatible]

/-- Earlier body patches can disagree; body-final observations remain unchanged. -/
theorem body_final (body : List (Assignment n)) (first second : Bytes n) (index : Fin n)
    (covered : (lastWrite body index).isSome = true) :
    applyAssignments body first index = applyAssignments body second index := by
  rw [apply_last,apply_last]
  cases h : lastWrite body index <;> simp_all

theorem typed_prefix (typed body : List (Assignment n)) (selected : Assignment n)
    (member : selected ∈ typed) (agreed : typed.Pairwise RowAgreement.Agree) (initial : Bytes n) :
    selected.field.getBytes (applyAssignments (typed++body) initial) = selected.value ↔
      Compatible selected body := by
  rw [applyAssignments_append]
  exact readback_iff selected body _ (RowAgreement.getBytes_assignment_mem typed selected member initial agreed)

theorem rowDemand_readback (order : ByteOrder) (schema : Schema) (offset : Nat)
    (value : Schema.Values schema) (demand : Assignment n)
    (prepared : rowDemand n order schema offset value = .ok demand)
    (typed body : List (Assignment n)) (member : demand ∈ typed)
    (agreed : typed.Pairwise RowAgreement.Agree) (compatible : Compatible demand body) (initial : Bytes n) :
    ((Schema.readRow order schema offset).run (eagerBuffer (typed++body) initial)).value = .ok value := by
  have raw := (typed_prefix typed body demand member agreed initial).mpr compatible
  unfold rowDemand wireDemand at prepared
  split at prepared
  · next fits =>
    cases prepared
    rw [eagerBuffer_eq]
    simp only [Schema.readRow,GrowRead.value_bind]
    rw [GrowRead.readSpan_field (⟨offset⟩ : Span (rowSize schema))
      (⟨n,applyAssignments (typed++body) initial⟩ : Buffer) fits]
    change Except.bind (.ok ((⟨offset,fits⟩ : Field n (rowSize schema)).getBytes
      (applyAssignments (typed++body) initial))) _ = _
    rw [raw]
    change Except.ok (Schema.interpret order schema ((Schema.interpret order schema).symm value)) = _
    rw [Equiv.apply_symm_apply]
  · cases prepared
/-- A conflicting final write cannot be repaired by any initial/header bytes. -/
theorem final_conflict (selected : Assignment n) (body : List (Assignment n)) (j : Fin selected.width)
    (last : lastWrite body (selected.field.index j) = some value) (different : value ≠ selected.value j)
    (initial : Bytes n) : selected.field.getBytes (applyAssignments body initial) ≠ selected.value := by
  intro equal
  have point := congrFun equal j
  change applyAssignments body initial (selected.field.index j) = selected.value j at point
  rw [apply_last,last] at point
  exact different point

end ElfDenotation.ScheduleAudit.FinalWriter
