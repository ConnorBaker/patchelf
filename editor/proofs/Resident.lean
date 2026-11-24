import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
set_option linter.unusedSimpArgs false
open Editor Editor.Dynamic
open private Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.offset Operand.width assign nameIndex require from Editor.Dynamic
open private atIndex from Editor.StringPool
namespace Resident
deriving instance ReflBEq for Role

def firstStored (pool : ByteArray) (i : Nat) (name : ByteArray) : Option Nat :=
  ((atIndex pool name i) <|> StringPool.stored pool name).map Subtype.val

private theorem chosen {pool name : ByteArray} {i k : Nat} (clean : 0 ∉ name.data)
    (h : firstStored pool i name = some k) :
    (nameIndex i name).run pool = .ok (k,pool) := by
  unfold firstStored at h
  cases hit : atIndex pool name i <|> StringPool.stored pool name with
  | none => simp [hit] at h
  | some x =>
    obtain rfl : x.val = k := by simpa [hit] using h
    simp [nameIndex,StateT.run,clean,StringPool.internAt,hit]

private def role (r : Reference) := Operand.role (Reference.toOperand r)
private def idx (r : Reference) := Operand.index (Reference.toOperand r)
private def spelling (r : Reference) := Reference.name r

def writes (f : Header.Format) (request : Request) (winner : Reference → Nat)
    (ws : Header.Writes) (r : Reference) : Header.Writes :=
  if (request (role r,spelling r)).2 == spelling r || winner r == idx r then ws else
    (Operand.offset (Reference.toOperand r), f.encode (winner r) (Operand.width (Reference.toOperand r))) :: ws

private theorem fixedFold {σ α β ε : Type} (s : σ) (xs : List α)
    (step : σ × β → α → Except ε (σ × β)) (update : β → α → β)
    (same : ∀ x ∈ xs, ∀ acc, step (s,acc) x = .ok (s,update acc x)) (acc : β) :
    xs.foldlM step (s,acc) = .ok (s,xs.foldl update acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldl_cons,same x List.mem_cons_self]
    exact ih (fun a ha => same a (List.mem_cons_of_mem _ ha)) _

/-- Resident requests keep this pool and produce only the elected encoded-word assignments. -/
theorem assignResident {f : Header.Format} {pool : ByteArray} {rs : List Reference} {request : Request}
    (winner : Reference → Nat) (keep : Bool)
    (plain : ∀ r ∈ rs, (request (role r,spelling r)).2 ≠ spelling r → keep = false ∨ role r = .dynamic 29)
    (roles : ∀ r ∈ rs, (request (role r,spelling r)).1 = role r)
    (changed : ∀ r ∈ rs, let n := (request (role r,spelling r)).2
      n ≠ spelling r → 0 ∉ n.data ∧ firstStored pool (idx r) n = some (winner r) ∧
        winner r < 256^(Operand.width (Reference.toOperand r))) :
    assign f pool rs request keep = .ok (pool, rs.foldl (writes f request winner) []) := by
  unfold assign
  apply fixedFold
  intro r hr acc
  have hr' := roles r hr
  have hc := changed r hr
  by_cases hs : (request (role r,spelling r)).2 = spelling r
  · simp only [role,idx,spelling] at *
    simp [writes,role,idx,spelling,hr',beq_self_eq_true,bne,hs,pure,Except.pure]
  · obtain ⟨clean,hit,bound⟩ := hc hs
    obtain ⟨dep,son⟩ : (keep && (role r == .dynamic 1 || role r == .versionFile)) = false ∧
        (keep && role r == .dynamic 14) = false := by
      rcases plain r hr hs with h|h
      · simp [h]
      · rw [h]; cases keep <;> decide
    have choice := chosen clean hit
    have hn := beq_eq_false_iff_ne.mpr hs
    simp only [role,idx,spelling] at *
    simp only [writes,role,idx,spelling,hr',beq_self_eq_true,bne,hn,Bool.false_eq_true,ite_false,Bool.false_and,
      Bool.not_false,Bool.true_eq,Bool.false_or,dep,son,ite_true]
    simp [choice,bind,Except.bind,pure,Except.pure,require,bound]


theorem firstStored_of_read {pool : ByteArray} {i : Nat} {name : ByteArray}
    (h : StringPool.lookup pool i = .ok name) : firstStored pool i name = some i := by
  unfold firstStored atIndex
  split <;> rename_i eq <;> rw [h] at eq
  · cases eq; simp
  · contradiction
end Resident
