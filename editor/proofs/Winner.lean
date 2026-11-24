import Resident
open Editor Editor.Dynamic
open private Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.width Role.isPath assign from Editor.Dynamic
open private spelling role idx from Resident
namespace Fit
/-- A fitting edit with unchanged first-choice indices traverses the real assignment fold without writing a word. -/
theorem assignSame (pool : ByteArray) (f : Header.Format) (refs : List Reference) (path : ByteArray) (keep : Bool)
    (clean : 0 ∉ path.data)
    (rows : ∀ r ∈ refs, Role.isPath (Operand.role (Reference.toOperand r)) = true → Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok path ∧ (Operand.index (Reference.toOperand r)) < 256^(Operand.width (Reference.toOperand r))) :
    assign f pool refs (setSearchPath false path) keep = .ok (pool,[]) := by
  let i := fun r : Reference => Operand.index (Reference.toOperand r)
  have result : assign f pool refs (setSearchPath false path) keep =
      .ok (pool,refs.foldl (Resident.writes f (setSearchPath false path) i) []) := by
    apply Resident.assignResident
    all_goals
      intro r hr
      by_cases p : Role.isPath (Operand.role (Reference.toOperand r))
      · obtain ⟨same,read,fits⟩ := rows r hr p
        have resident := Resident.firstStored_of_read read
        simp only [setSearchPath,role,idx,spelling,p,ite_true,i]
        grind
      · simp [setSearchPath,role,spelling,p]
  have stay (acc : Header.Writes) : refs.foldl (Resident.writes f (setSearchPath false path) i) acc = acc := by
    clear result rows
    induction refs generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp [List.foldl_cons,ih,Resident.writes,i,idx]
  exact (stay [] ▸ result)
end Fit
