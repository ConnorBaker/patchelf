import FittingGuard
open Editor Editor.Dynamic
open private Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.width
  Operand.offset Role.isPath fixedIndices assign nameIndex require from Editor.Dynamic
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

private theorem eqRole {a b : Role} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | exact rfl | contradiction | congr 1; exact eq_of_beq h

theorem fixedAssignment (f : Header.Format) (pool : ByteArray) (refs : List Reference) (request : Request) (keep : Bool)
    (fixedRows : fixedIndices pool refs request = true) : assign f pool refs request keep = .ok (pool,[]) := by
  unfold assign
  generalize h : StateT.run (m := Except String) (σ := ByteArray) (α := Header.Writes) (List.foldlM _ _ refs) pool = result
  have ident : result = .ok ([],pool) := by
    rw [←h]
    apply fixed
    intro r hr
    have yes := List.all_eq_true.mp fixedRows r hr
    generalize q : request (Operand.role (Reference.toOperand r),Reference.name r) = pair
    obtain ⟨tag,name⟩ := pair
    simp only [q] at yes
    obtain ⟨role,admitted⟩ := Bool.and_eq_true_iff.mp yes
    have counts := eqRole role
    have diff : (tag != Operand.role (Reference.toOperand r)) = false := by change (!(tag == _)) = false; rw [role]; rfl
    by_cases equal : name = Reference.name r
    · simp [equal,diff,StateT.run,StateT.pure]; rfl
    · have more := (Bool.or_eq_true_iff.mp admitted).resolve_left (fun ok => equal (eq_of_beq ok))
      obtain ⟨x,read⟩ := Bool.and_eq_true_iff.mp more
      obtain ⟨y,width⟩ := Bool.and_eq_true_iff.mp x
      obtain ⟨tag29,clean⟩ := Bool.and_eq_true_iff.mp y
      have nuls : 0 ∉ name.data := by simpa using clean
      have looked : StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok name := by
        cases k : StringPool.lookup pool (Operand.index (Reference.toOperand r)) <;> simp_all [Except.toOption]
      have tag' := eqRole tag29
      have old : Operand.role (Reference.toOperand r) = .dynamic 29 := counts.symm.trans tag'
      have op : (nameIndex (Operand.index (Reference.toOperand r)) name false none).run pool =
          .ok ((Operand.index (Reference.toOperand r)),pool) := by
        simp [nameIndex,StateT.run,nuls,StringPool.internAt_of_read nuls looked]
      have dep : (Operand.role (Reference.toOperand r) == .dynamic 1 || Operand.role (Reference.toOperand r) == .versionFile) = false := by rw [old]; rfl
      have son : (Operand.role (Reference.toOperand r) == .dynamic 14) = false := by rw [old]; rfl
      simp [diff,equal,dep,son,StateT.run,StateT.bind,StateT.pure,require,of_decide_eq_true width]
      change ((nameIndex _ name false none).run pool >>= _) = _
      rw [op]
      simp [bind,Except.bind,require,of_decide_eq_true width]
      rfl
  rw [ident]; rfl
theorem sameAssignment (f : Header.Format) (pool : ByteArray) (refs : List Reference) (request : Request)
    (keep : Bool) (clean : Header.Writes) :
    (if !clean.isEmpty && fixedIndices pool refs request then pure (pool,[]) else assign f pool refs request keep) =
      assign f pool refs request keep := by
  split
  · exact (fixedAssignment _ _ _ _ _ (Bool.and_eq_true_iff.mp ‹_›).2).symm
  · rfl
end Fit
