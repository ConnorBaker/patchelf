import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Offers Reference Reference.name Reference.toOperand Operand.offset Operand.width Operand.role retainIndices licensedWord require from Editor.Dynamic

namespace FieldOwner
private def key (r : Reference) (w : Nat × ByteArray) (req : Request) :=
  Operand.offset (Reference.toOperand r) == w.1 && Operand.width (Reference.toOperand r) == w.2.size &&
    (req (Operand.role (Reference.toOperand r),Reference.name r)).2 != Reference.name r
private def elected (rs : List Reference) (req : Request) (w : Nat × ByteArray) :=
  (rs.find? (key · w req)).map fun r => (req (Operand.role (Reference.toOperand r),Reference.name r)).2
theorem identified {rs req w} (n : Option ByteArray)
    (agree : ∀ r ∈ rs, key r w req → some (req (Operand.role (Reference.toOperand r),Reference.name r)).2 = n)
    (present : n.isSome → ∃ r ∈ rs, key r w req) : elected rs req w = n := by
  unfold elected
  cases h : rs.find? (key · w req) with
  | some r => exact agree r (List.mem_of_find?_eq_some h) (List.find?_some (p := fun r => key r w req) h)
  | none =>
    cases n with
    | none => rfl
    | some _ => obtain ⟨r,m,hit⟩ := present rfl; exact False.elim (List.find?_eq_none.mp h r m hit)
private def recover (src pool : ByteArray) (spans : List Area) (rs : List Reference)
    (request : Request) (keep : Bool) (ws : Writes) : Except String Writes := do
  if preserves src spans ws then return ws
  let err := "name assignment changes observed storage"
  require (!keep) err
  ws.mapM fun w => do
    if preserves src spans [w] then return w
    let some r := rs.find? (key · w request) | throw err
    let some i := licensedWord src pool (request (Operand.role (Reference.toOperand r),Reference.name r)).2 spans w.1 w.2.size | throw err
    return (w.1,(format src).encode i w.2.size)

private theorem rows {α β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {a : α → m γ} {b : β → m γ}
    {forget : α → β} (os : List α) (same : ∀ o ∈ os, a o = b (forget o)) :
    os.mapM a = (os.map forget).mapM b := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [List.map_cons,List.mapM_cons,same o List.mem_cons_self,ih (fun x h => same x (List.mem_cons_of_mem _ h))]

theorem equal {src pool spans rs req keep} (os : Offers)
   (owners : ∀ o ∈ os, elected rs req o.1 = o.2) :
    retainIndices src pool spans keep os = recover src pool spans rs req keep (os.map Prod.fst) := by
  simp only [retainIndices,recover]
  split
  · rfl
  · congr 1
    funext _
    apply rows
    intro ⟨w,n⟩ mem
    have h := owners _ mem
    simp only [elected] at h
    dsimp only
    split
    · rfl
    · cases found : rs.find? (key · w req) with
      | none => rw [found,Option.map_none] at h; rw [←h]
      | some r => rw [found,Option.map_some] at h; rw [←h]; rfl
end FieldOwner
