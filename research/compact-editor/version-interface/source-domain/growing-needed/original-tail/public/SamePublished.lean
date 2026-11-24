import SourcePublication
open Editor Header Dynamic
namespace Wheel
/-- Every two successful source constructions for the same package and request
supply the very same intermediate file and the same public output. -/
theorem samePublished {src : ByteArray} {file old new path : String} (a b : Publication src file old new path) :
    emit src a.firstWrites = emit src b.firstWrites ∧
    emit (emit src a.firstWrites) a.secondWrites = emit (emit src b.firstWrites) b.secondWrites := by
  have first := Except.ok.inj ((a.firstEdit none).symm.trans (b.firstEdit none))
  have second := a.dependencies.1
  rw [first] at second
  exact ⟨first,by rw [first]; exact Except.ok.inj (second.symm.trans b.dependencies.1)⟩
end Wheel
