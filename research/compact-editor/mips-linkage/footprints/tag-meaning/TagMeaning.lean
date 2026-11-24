import Std.Data.TreeMap.Lemmas
namespace TagMeaning
def index (rows : List α) (tag value : α → Nat) : Std.TreeMap Nat (Option Nat) :=
  rows.foldr (fun r t => t.insert (tag r) (if t.contains (tag r) then none else some (value r))) {}

def multiplicity (value : α → Nat) : List α → Option (Option Nat)
  | [] => none
  | [r] => some (some (value r))
  | _ => some none

def lookup (rows : List α) (tag value : α → Nat) (k : Nat) :=
  multiplicity value (rows.filter (fun r => tag r == k))

private theorem cons (value : α → Nat) (r : α) (xs : List α) :
    some (if (multiplicity value xs).isSome then none else some (value r)) = multiplicity value (r::xs) := by
  cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

theorem lookup_index (rows : List α) (tag value : α → Nat) (k : Nat) :
    (index rows tag value)[k]? = lookup rows tag value k := by
  induction rows with
  | nil => simp [index, lookup, multiplicity]
  | cons r rs ih =>
    change ((index rs tag value).insert (tag r) (if (index rs tag value).contains (tag r) then none else some (value r)))[k]? = _
    rw [Std.TreeMap.getElem?_insert]
    by_cases h : tag r = k
    · rw [h, Std.TreeMap.contains_eq_isSome_getElem?, ih]; simp
      simp only [lookup, List.filter_cons, h, beq_self_eq_true, ite_true]
      apply cons
    · simp [h, ih, lookup]

theorem tagPresent (rows : List α) (tag value : α → Nat) (k : Nat) :
    (index rows tag value).contains k = rows.any (fun r => tag r == k) := by
  have saw (xs : List α) : xs.any (fun r => tag r == k) = !(xs.filter (fun r => tag r == k)).isEmpty := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : tag x = k <;> simp [h, ih]
  rw [Std.TreeMap.contains_eq_isSome_getElem?, lookup_index, saw]
  unfold lookup
  cases rows.filter (fun r => tag r == k) with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

def single (xs : List α) (why : String) : Except String α :=
  match xs with | [x] => .ok x | _ => .error why

theorem tagValue (rows : List α) (tag value : α → Nat) (k : Nat) (why : String) :
    ((index rows tag value)[k]?.join).elim (.error why) Except.ok =
      (do return value (← single (rows.filter (fun r => tag r == k)) why)) := by
  rw [lookup_index]; unfold lookup
  cases rows.filter (fun r => tag r == k) with
  | nil => rfl
  | cons x xs => cases xs <;> rfl
end TagMeaning
