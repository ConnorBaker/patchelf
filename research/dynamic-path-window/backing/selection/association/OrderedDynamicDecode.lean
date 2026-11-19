import SourceProgramReadback
import DynamicSemanticRealization
namespace ElfDenotation.OrderedDynamicDecode
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open SharedDocument DirectBoundary

private theorem reached_entry (observed : SharedDynamicFormat.decodeEntry source pool row = .ok entry)
    (texts : ∀ text, entry.text = some text →
      readText target targetPool.offset targetPool.size entry.row.2.1.val = .ok text) :
    SharedDynamicFormat.decodeEntry target targetPool row = .ok entry := by
  cases tag : stringTag row.1.val with
  | false => simpa [SharedDynamicFormat.decodeEntry,tag] using observed
  | true =>
    cases name : readText source pool.offset pool.size row.2.1.val with
    | error error => simp [SharedDynamicFormat.decodeEntry,tag,name] at observed
    | ok text =>
      have entryEq : entry = ⟨row,some text⟩ := by
        simpa [SharedDynamicFormat.decodeEntry,tag,name] using observed.symm
      subst entry
      simp [SharedDynamicFormat.decodeEntry,tag,texts text rfl]

private theorem relation_tail {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.tail ys.tail := by
  cases h with
  | nil => exact .nil
  | cons _ rest => exact rest

/-- Ordered enriched entry transport, with CString evidence only for reached entries. -/
theorem entries_transport
    (observed : List.Forall₂ (fun row entry =>
      SharedDynamicFormat.decodeEntry source pool row = .ok entry) rows entries)
    (texts : ∀ entry ∈ entries, ∀ text, entry.text = some text →
      readText target targetPool.offset targetPool.size entry.row.2.1.val = .ok text) :
    rows.mapM (SharedDynamicFormat.decodeEntry target targetPool) = .ok entries := by
  apply List.mapM_eq_ok_iff_forall₂.mpr
  induction observed with
  | nil => exact .nil
  | @cons row entry rows entries head tail ih =>
    apply List.Forall₂.cons
    · apply reached_entry head
      intro text eq
      exact texts entry (by simp) text eq
    · exact ih (fun e mem => texts e (by simp [mem]))

theorem source_dynamic (before : Boundary source) :
    SharedDynamicFormat.decode dynamicOwners source before.image.order before.image.programs =
      .ok before.image.dynamic := by
  have observed := before.imageRead
  unfold SharedDocument.decode at observed
  simp only [Bind.bind,Except.bind] at observed
  cases head : runtimeHeader source with
  | error e => simp only [head,reduceCtorEq] at observed
  | ok pair =>
    rcases pair with ⟨order,header⟩
    simp only [head] at observed
    cases programsRead : readPrograms source order header with
    | error e => simp only [programsRead,reduceCtorEq] at observed
    | ok programs =>
      simp only [programsRead] at observed
      cases decoded : SharedDynamicFormat.decode dynamicOwners source order programs with
      | error e => simp only [decoded,reduceCtorEq] at observed
      | ok dynamic =>
        simp only [decoded] at observed
        repeat' first | split at observed | cases observed
        all_goals simp_all only [Pure.pure,Except.pure,Except.ok.injEq]
        all_goals rw [← observed]; exact decoded

/-- Full actual decode of the surviving source suffix, including nonstring entries. -/
theorem decode_tail (before : Boundary source) (target : Buffer) (programs : List Program)
    (order : ByteOrder)
    (rowsRead : readDynamic target order programs = .ok before.image.dynamic.rows.tail)
    (poolRead : SharedDynamicFormat.decodePool dynamicOwners target programs
      before.image.dynamic.rows.tail = .ok before.image.dynamic.pool)
    (texts : ∀ entry ∈ before.image.dynamic.entries.tail, ∀ text, entry.text = some text →
      readText target before.image.dynamic.pool.offset before.image.dynamic.pool.size
        entry.row.2.1.val = .ok text) :
    SharedDynamicFormat.decode dynamicOwners target order programs =
      .ok ⟨before.image.dynamic.rows.tail,before.image.dynamic.pool,before.image.dynamic.entries.tail⟩ := by
  have decoded := (SharedDynamicFormat.decode_sound dynamicOwners (source_dynamic before)).2.2
  have relation := List.mapM_eq_ok_iff_forall₂.mp decoded
  have tail := relation_tail relation
  have entries := entries_transport (targetPool := before.image.dynamic.pool) tail texts
  simp only [SharedDynamicFormat.decode,rowsRead,poolRead,entries,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.OrderedDynamicDecode
