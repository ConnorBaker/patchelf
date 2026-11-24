import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Dynamic
open private Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.width
  Role.isPath fixedIndices from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit
theorem fittingIndices (pool : ByteArray) (refs : List Reference) (path : ByteArray)
    (clean : 0 ∉ path.data)
    (rows : ∀ r ∈ refs, Role.isPath (Operand.role (Reference.toOperand r)) = true →
      Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok path ∧
      Operand.index (Reference.toOperand r) < 256^(Operand.width (Reference.toOperand r))) :
    fixedIndices pool refs (setSearchPath false path) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  by_cases h : Role.isPath (Operand.role (Reference.toOperand r))
  · obtain ⟨tag,read,bound⟩ := rows r hr h
    have yes : Role.isPath (.dynamic 29) = true := rfl
    have same : (Role.dynamic 29 == Role.dynamic 29) = true := rfl
    simp [setSearchPath,h,tag,yes,same,clean,read,bound, Except.toOption]
  · have eq : (Operand.role (Reference.toOperand r) == Operand.role (Reference.toOperand r)) = true := by
      cases Operand.role (Reference.toOperand r) <;> first | rfl | change (_ == (_ : Nat)) = true; simp
    simp [setSearchPath,h,eq]
end Fit
