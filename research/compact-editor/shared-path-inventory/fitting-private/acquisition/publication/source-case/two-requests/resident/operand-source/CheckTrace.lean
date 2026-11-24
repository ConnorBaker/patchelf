import NumericSource
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.ss Image.dynamic Image.active Image.pool Image.operandAbi Image.symbolOperands Image.operandTable
  Image.operandQuery Image.dynamicOperands Image.versionOperandsAt Image.operands Reference Reference.toOperand
  Operand Operand.mk Operand.role Operand.index Operand.width Operand.offset from Editor.Dynamic
open PackageOperands
open private verified held emptyPool headArea from NumericSource
namespace PackageTrace
deriving instance DecidableEq for Area, Entry

private theorem spansSame (q : Query α) (a b : ByteArray)
    (reading : ∀ x ∈ q.spans a, x.bytes b = x.bytes a) : q.spans b = q.spans a := by
  induction q with
  | done => rfl
  | bytes x next ih =>
    simp only [Query.spans,reading x (by simp [Query.spans])]
    exact congrArg (List.cons x) (ih _ (fun y m => reading y (List.mem_cons_of_mem _ m)))

/-- Both executions accept with the same result and same ordered byte demands. -/
def checked [DecidableEq α] (src : ByteArray) (ws : Writes) (prior next : Reading α) :
    Option {x : α // eval src prior = .ok x ∧ eval (emit src ws) next = .ok x ∧
      next.run.spans (emit src ws) = prior.run.spans src} := do
  let ⟨x,hx⟩ ← (witness (eval src prior)).toOption
  let ⟨safe⟩ ← verified (Fit.Local.permits next.run src ws = true)
  let ⟨same⟩ ← verified (next.run.spans src = prior.run.spans src)
  let ⟨result⟩ ← verified ((eval src next).toOption = some x)
  have result' : eval src next = .ok x := by cases h : eval src next <;> simp_all [Except.toOption]
  have h := Bool.and_eq_true_iff.mp safe
  return ⟨x,hx,(Fit.Local.same _ _ _ safe).trans result',(spansSame _ _ _ (fun a ha =>
    OldStorage.emit_keeps _ _ _ _ h.1 ha (of_decide_eq_true (List.all_eq_true.mp h.2 _ ha)))).trans same⟩

end PackageTrace
