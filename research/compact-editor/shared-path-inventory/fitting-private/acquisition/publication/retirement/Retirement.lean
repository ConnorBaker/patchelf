import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Dynamic Editor.Header
open private Image Image.strtab Reference Reference.toOperand Reference.name Operand.role Operand.index Operand.offset
  Role.isPath pathRetirement retire from Editor.Dynamic
open Std.Rco.HasRcoIntersection (intersection)
namespace Fit

private abbrev idx (r : Reference) := Operand.index (Reference.toOperand r)
private abbrev field (r : Reference) := Operand.offset (Reference.toOperand r)
private abbrev role (r : Reference) := Operand.role (Reference.toOperand r)
private def sibling (r t : Reference) : Bool :=
  field t != field r && idx t + (Reference.name t).size == idx r + (Reference.name r).size

/-- Width available before the first differently located name using the old terminator. -/
def freePrefix (r : Reference) (refs : List Reference) : Nat :=
  ((Reference.name r).size :: refs.filterMap (fun t =>
    if sibling r t then some (idx t - idx r) else none)).min (by simp)

private theorem fold_free (r : Reference) (refs : List Reference) (start : Nat) :
    refs.foldl (fun n t => if sibling r t then min n (idx t-idx r) else n) start =
    (start :: refs.filterMap (fun t => if sibling r t then some (idx t-idx r) else none)).min (by simp) := by
  change _ = List.foldl min start _
  induction refs generalizing start with
  | nil => rfl
  | cons a t ih => cases h : sibling r a <;> simp [h, ih]

/-- Agreeing bytes survive the original-to-candidate copy on every nonempty intersection. -/
private theorem copy_agree (src raw : ByteArray) (pos : Nat) (a : Area)
    (agree : preserves src [a] [(pos,raw)] = true) :
    let lo := max pos a.pos
    let hi := min (pos + raw.size) a.stop
    lo < hi → src.copySlice lo raw (lo-pos) (hi-lo) = raw := by
  intro lo hi h
  have e : src.extract lo hi = raw.extract (lo-pos) (hi-pos) := by
    simpa [preserves,intersection,lo,hi,Nat.not_le_of_lt h] using agree
  have bound : hi ≤ src.size := by
    have lengths := congrArg ByteArray.size e
    simp only [ByteArray.size_extract] at lengths
    dsimp [lo,hi] at *; omega
  rw [ByteArray.copySlice_eq_append,show lo+(hi-lo)=hi by omega,e]
  have minLen : min (hi-lo) (src.data.size-lo) = hi-lo := by
    change min (hi-lo) (src.size-lo) = _; omega
  rw [minLen,show lo-pos+(hi-lo)=hi-pos by dsimp [lo]; omega]
  simp only [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega : lo-pos ≤ hi-pos)]
  change raw.extract 0 (max (hi-pos) raw.size) = raw
  simp

private theorem skip {α β : Type} (f : α → β → Id (ForInStep β)) (left tail : List α) (x : β)
    (keep : ∀ a ∈ left, f a x = .yield x) :
    forIn (left ++ tail) x f = forIn tail x f := by
  induction left with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,List.forIn_cons,keep a List.mem_cons_self]
    exact ih fun t ht => keep t (List.mem_cons_of_mem _ ht)

private theorem fixed {α β : Type} {f : α → β → Id (ForInStep β)} {as : List α} {x : β}
    (keep : ∀ a ∈ as, f a x = .yield x) : forIn as x f = x := by
  have h := skip f as [] x keep
  rw [List.append_nil] at h
  exact h

private theorem alone {α β : Type} {f : α → β → Id (ForInStep β)} {left right : List α} {r : α} {x y : β}
    (keep : ∀ t ∈ left ++ right, ∀ q, f t q = .yield q) (hit : f r x = .yield y) :
    forIn (left ++ r :: right) x f = y := by
  rw [skip f left _ _ (fun t ht => keep t (List.mem_append_left _ ht) x),List.forIn_cons,hit]
  change forIn right y f = y
  exact fixed fun t ht => keep t (List.mem_append_right _ ht) y

theorem retirement {v : Image} {src path : ByteArray} {spans : List Area} {left right : List Reference} {r : Reference}
    (elected : role r = .dynamic 29) (changed : path ≠ Reference.name r)
    (other : ∀ t ∈ left ++ right, Role.isPath (role t) = false ∨ Reference.name t = path)
    (agree : preserves src spans [((Image.strtab v).file.pos + idx r,
      StringPool.fillPath (Reference.name r) path (freePrefix r (left ++ r :: right)))] = true) :
    pathRetirement v src spans (left ++ r :: right) (setSearchPath false path) false =
      .ok [(idx r,StringPool.fillPath (Reference.name r) path (freePrefix r (left ++ r :: right)))] := by
  apply congrArg Except.ok
  unfold retire
  apply alone
  · intro t ht q
    rcases other t ht with notPath | same
    · simp [notPath]; rfl
    · cases isPath : Role.isPath (role t) <;> simp [isPath,setSearchPath,same] <;> rfl
  · have yes : Role.isPath (.dynamic 29) = true := rfl
    simp only [elected,yes,setSearchPath,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      beq_eq_false_iff_ne.mpr changed]
    let raw := StringPool.fillPath (Reference.name r) path (freePrefix r (left ++ r :: right))
    let pos := (Image.strtab v).file.pos + idx r
    have eqFree := fold_free r (left ++ r :: right) (Reference.name r).size
    unfold sibling idx field at eqFree
    rw [eqFree]
    change ForInStep.yield [(idx r, forIn (m := Id) spans raw _)] = ForInStep.yield [(idx r,raw)]
    congr 3
    apply fixed
    intro a ha
    have one : preserves src [a] [(pos,raw)] = true := by
      simp only [preserves,List.all_eq_true] at agree ⊢
      exact fun w hw b hb => by obtain rfl := List.mem_singleton.mp hb; exact agree w hw _ ha
    split
    · next h => exact congrArg ForInStep.yield (copy_agree src raw pos a one h)
    · rfl
end Fit
