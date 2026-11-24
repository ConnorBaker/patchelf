import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Dynamic
open private Reference Reference.mk Reference.name Reference.toOperand Operand Operand.mk Operand.role Operand.index Operand.width Operand.offset Role.isPath assign nameIndex require from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit
private theorem fixed {σ α ε : Type} (s : σ) (xs : List α) (step : Header.Writes → α → StateT σ (Except ε) Header.Writes)
    (same : ∀ x ∈ xs, (step [] x).run s = .ok ([],s)) :
    (xs.foldlM step []).run s = .ok ([],s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons]
    show (do let (w,s') ← (step [] x).run s; (xs.foldlM step w).run s') = _
    rw [same x List.mem_cons_self]
    exact ih fun a ha => same a (List.mem_cons_of_mem _ ha)

/-- A fitting edit with unchanged first-choice indices traverses the real assignment fold without writing a word. -/
theorem assignSame (pool : ByteArray) (f : Header.Format) (refs : List Reference) (path : ByteArray) (keep : Bool)
    (clean : 0 ∉ path.data)
    (rows : ∀ r ∈ refs, Role.isPath (Operand.role (Reference.toOperand r)) = true → Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok path ∧ (Operand.index (Reference.toOperand r)) < 256^(Operand.width (Reference.toOperand r))) :
    assign f pool refs (setSearchPath false path) keep = .ok (pool,[]) := by
  unfold assign
  generalize h : StateT.run (m := Except String) (σ := ByteArray) (α := Header.Writes) (List.foldlM _ _ refs) pool = result
  have ident : result = .ok ([],pool) := by
    rw [← h]
    apply fixed
    intro r hr
    by_cases hp : Role.isPath (Operand.role (Reference.toOperand r))
    · obtain ⟨role,lookup,bound⟩ := rows r hr hp
      have yes : Role.isPath (.dynamic 29) = true := rfl
      have same : (Role.dynamic 29 != .dynamic 29) = false := rfl
      have dep : (Role.dynamic 29 == .dynamic 1 || Role.dynamic 29 == .versionFile) = false := rfl
      have son : (Role.dynamic 29 == .dynamic 14) = false := rfl
      by_cases eq : path = Reference.name r <;>
        simp [setSearchPath,role,yes,same,dep,son,eq,nameIndex,clean,require,bound,
          StringPool.internAt_of_read clean lookup,StateT.run,StateT.pure,StateT.bind]
      all_goals first | rfl | skip
      change ((nameIndex _ path false none).run pool >>= _) = _
      have idx : (nameIndex (Operand.index (Reference.toOperand r)) path false none).run pool =
          .ok ((Operand.index (Reference.toOperand r)),pool) := by
        simp [nameIndex,StateT.run,clean,StringPool.internAt_of_read clean lookup]
      rw [idx]
      simp [bind,Except.bind,bound,require]
      rfl
    · have idr : (Operand.role (Reference.toOperand r) != Operand.role (Reference.toOperand r)) = false := by
        cases Operand.role (Reference.toOperand r) <;> first | rfl | change (!( _ == (_ : Nat))) = false; simp
      simp [setSearchPath,hp,idr,StateT.run,StateT.pure]
      rfl
  rw [ident]; rfl
end Fit
