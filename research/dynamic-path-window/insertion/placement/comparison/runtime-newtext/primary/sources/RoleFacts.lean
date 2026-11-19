import RoleCore
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2
import Std.WP
set_option experimental.vcgen true
namespace ElfDenotation.LocalRoles.RoleCore
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore Std.WP Lean.Order

def EntryObserved (source : Buffer) (base size : Nat) (entry : Entry) : Prop :=
  if stringTag entry.row.1.val then ∃ t, entry.text = some t ∧
    ((cstringAt base size entry.row.2.1.val).run source).value = .ok t.val
  else entry.text = none

structure Sound (view : Observation source) : Prop where
  headerObserved : runtimeHeader source = .ok (view.order,view.header)
  programsObserved : readPrograms source view.order view.header = .ok view.programs
  dynamicObserved : readDynamic source view.order view.programs = .ok (RoleCore.dynamic view)
  poolAddressObserved : required (RoleCore.dynamic view) 5 = .ok view.pool.address
  poolSizeObserved : required (RoleCore.dynamic view) 10 = .ok view.pool.size
  poolObserved : mapExtent source view.programs view.pool.address view.pool.size = .ok view.pool
  rangesObserved : opaqueRanges source view.programs (RoleCore.dynamic view) = .ok view.retainedRanges
  entryObserved : ∀ e ∈ view.entries, EntryObserved source view.pool.offset view.pool.size e

theorem mapExtent_fields (success : mapExtent source programs address size = .ok extent) :
    extent.address = address ∧ extent.size = size := by
  unfold mapExtent at success
  split at success
  · rename_i noWrap
    cases attached : MonadAttach.attach (mapped (segments programs) address size) with
    | error e => simp [attached, Bind.bind, Except.bind] at success
    | ok offset =>
      simp only [attached,Bind.bind,Except.bind] at success
      split at success
      · cases success; exact ⟨rfl,rfl⟩
      · cases success
  · cases success

theorem entry_sound (success : (do
    let text ← if stringTag row.1.val then some <$> readText source base size row.2.1.val else pure none
    return (⟨row,text⟩ : Entry)) = .ok entry) :
    row = entry.row ∧ EntryObserved source base size entry := by
  by_cases classified : stringTag row.1.val
  · cases read : readText source base size row.2.1.val with
    | error e => simp [classified,read,Bind.bind,Except.bind] at success
    | ok text =>
      simp [classified,read,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
      subst entry
      exact ⟨rfl,by simpa [EntryObserved,classified] using (show ∃t, some text = some t ∧ _ from ⟨text,rfl,readText_observed read⟩)⟩
  · simp [classified,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
    subst entry
    exact ⟨rfl,by simp [EntryObserved,classified]⟩

theorem entries_sound {rows : List NameOnly.RuntimeCore.Dynamic} {entries : List Entry} (success : rows.mapM (fun row => do
    let text ← if stringTag row.1.val then some <$> readText source base size row.2.1.val else pure none
    return (⟨row,text⟩ : Entry)) = .ok entries) :
    rows = entries.map Entry.row ∧ ∀ e ∈ entries, EntryObserved source base size e := by
  have relation := (List.mapM_eq_ok_iff_forall₂.mp success).imp fun _ _ h => entry_sound h
  have rowsEq : List.Forall₂ Eq rows (entries.map Entry.row) :=
    List.forall₂_map_right_iff.mpr (relation.imp fun _ _ h => h.1)
  refine ⟨by simpa only [List.forall₂_eq_eq_eq] using rowsEq,?_⟩
  intro e member
  obtain ⟨i,bound,rfl⟩ := List.getElem_of_mem member
  have facts := List.forall₂_iff_get.mp relation
  exact (facts.2 i (by omega) bound).2

@[spec low] theorem observed_spec (x : Except String α) :
    Triple x True (fun a => x = .ok a) (fun _ => True) := by
  constructor
  cases x <;> intro _ <;> trivial

theorem observe_sound (success : observe source = .ok view) : Sound view := by
  have spec : Triple (observe source) True Sound (fun _ => True) := by
    vcgen [observe]
    have frame := mapExtent_fields (extent := pool) (by assumption)
    obtain ⟨rowsEq,entryFacts⟩ := entries_sound (entries := entries) (by assumption)
    constructor <;> dsimp [dynamic] at * <;> simp_all
  exact Except.of_eq_wp success (fun r => match r with | .ok v => Sound v | .error _ => True) (spec.le_wp trivial)

theorem observeKey_success (success : observeKey source = .ok k) :
    ∃ view, observe source = .ok view ∧ key view = k := by
  cases read : observe source with
  | error e => simp [observeKey,read] at success
  | ok view => exact ⟨view,rfl,by simpa [observeKey,read] using success⟩
#print axioms observe_sound
#print axioms observeKey_success
end ElfDenotation.LocalRoles.RoleCore
