import Editor.Dynamic

namespace OrderedNeeded

open Editor.Dynamic

/-- The input is the active sequence before DT_NULL. Each existing NEEDED slot
    takes the pending operand and makes its former operand pending. -/
def insert (v : Nat) : List WordRow → List WordRow
  | [] => [(1,v)]
  | r :: rs => if r.1 = 1 then (1,v) :: insert r.2 rs else r :: insert v rs

def names (rs : List WordRow) := rs.filterMap fun r => if r.1 = 1 then some r.2 else none

theorem order (v : Nat) (rs : List WordRow) : names (insert v rs) = v :: names rs := by
  induction rs generalizing v with
  | nil => simp [insert,names]
  | cons r rs ih => unfold names at ih ⊢; by_cases h : r.1 = 1 <;> simp [insert,h,ih]

theorem retains (rs : List WordRow) (v i : Nat) (r : WordRow) (atRow : rs[i]? = some r)
    (other : r.1 ≠ 1) : (insert v rs)[i]? = some r := by
  induction rs generalizing v i with
  | nil => simp at atRow
  | cons a as ih =>
    cases i with
    | zero => obtain rfl : a = r := by simpa using atRow
              simp [insert, other]
    | succ i => by_cases h : a.1 = 1 <;> simp [insert,h,ih _ _ (by simpa using atRow)]
end OrderedNeeded
