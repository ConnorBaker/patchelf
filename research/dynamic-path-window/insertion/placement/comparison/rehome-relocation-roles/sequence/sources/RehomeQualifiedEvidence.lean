import RehomeQueryAdmission
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore DirectBoundary GapInsertion TypedGapInsertion NameOnly.RuntimeCore
open private uniqueProgram in RehomeChoice.qualify
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem original_qualified (successful : qualifyRehome check src text = .ok evidence) :
    ∃ q, RehomeChoice.qualify src text = .ok q := by
  unfold qualifyRehome at successful
  unfold RehomeChoice.qualify
  cases b : readBoundary src with
  | error e => simp [b,Bind.bind,Except.bind] at successful
  | ok before =>
    simp only [b,Bind.bind,Except.bind] at successful ⊢
    repeat' first
      | split at successful <;> rename_i eqn <;> simp_all only [reduceCtorEq,Pure.pure,Except.pure]
      | split <;> rename_i eqn <;> simp_all only [reduceCtorEq]

    simp

theorem strong_of_qualified (successful : qualifyRehome check src text = .ok evidence)
    (run : TypedGapInsertion.realize src (some (.runpath,text)) = .ok r) :
    SymbolRunpathChoice.Effect src r.val text := by
  obtain ⟨q,_⟩ := original_qualified successful
  have eq : (RehomeChoice.fromQualified q).target=r.val := by
    unfold RehomeChoice.fromQualified
    split <;> rename_i eq
    · simp [run] at eq
    · cases Except.ok.inj (eq.symm.trans run); rfl
  exact eq ▸ (RehomeChoice.fromQualified q).effect
end ElfDenotation.RelocationNames
