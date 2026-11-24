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
  have result := Resident.assignResident (rs := refs) (request := setSearchPath false path)
    (pool := pool) (f := f) i keep (by
      intro r hr different
      by_cases yes : Role.isPath (Operand.role (Reference.toOperand r))
      · exact Or.inr (rows r hr yes).1
      · simp [setSearchPath,role,spelling,yes] at different) (by
      intro r hr
      by_cases yes : Role.isPath (Operand.role (Reference.toOperand r))
      · simp only [setSearchPath,role,spelling,yes,ite_true]; exact (rows r hr yes).1.symm
      · simp [setSearchPath,role,spelling,yes]) (by
      intro r hr
      by_cases yes : Role.isPath (Operand.role (Reference.toOperand r))
      · obtain ⟨rr,rd,lt⟩ := rows r hr yes
        simp only [setSearchPath,role,idx,spelling,yes,ite_true]
        exact fun _ => ⟨clean,Resident.firstStored_of_read rd,lt⟩
      · simp [setSearchPath,role,spelling,yes])
  have stay (acc : Header.Writes) : refs.foldl (Resident.writes f (setSearchPath false path) i) acc = acc := by
    clear result rows
    induction refs generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp [List.foldl_cons,ih,Resident.writes,i,idx]
  exact (stay [] ▸ result)
end Fit
