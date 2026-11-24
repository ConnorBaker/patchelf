import Audit

open Editor Editor.Dynamic
open private Image Image.operands Image.references Image.pool Operand Operand.index Reference Reference.mk
  namesAt readings from Editor.Dynamic

namespace RosterComparison

def originalReferences (v : Image) (b : ByteArray) : Except String (List Reference) := do
  (← Image.operands v b).mapM fun op => return Reference.mk op (← StringPool.lookup (Image.pool v) (Operand.index op))

theorem ordinary (v : Image) (b : ByteArray) :
    Image.references v b = originalReferences v b := rfl

private def original (pool : ByteArray) (ops : List Operand) (want : Observations) :
    Option {rs : List Reference // namesAt pool ops = .ok rs ∧ readings rs = want} := do
  let ⟨rs,found⟩ ← (witness (namesAt pool ops)).toOption
  if h : readings rs = want then some ⟨rs,found,h⟩ else none

/-- Every continuation of a completed stage sees the same ordered names, or the
    same absence. It may itself perform further projections, reject or publish. -/
theorem continuation (pool : ByteArray) (ops : List Operand) (want : Observations)
    (elected : Image.operands v b = .ok ops) (storage : Image.pool v = pool)
    (k : {rs : List Reference // Image.references v b = .ok rs ∧ readings rs = want} → Option α) :
    (do let ⟨rs,found,wanted⟩ ← original pool ops want
        k ⟨rs,by simp only [Image.references,elected,storage,bind,Except.bind,found],wanted⟩) =
      (Fit.referencesAt pool ops want elected storage >>= k) := by
  simp only [Fit.referencesAt,bind_assoc,pure_bind]
  rfl

end RosterComparison
