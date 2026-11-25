import Batteries.Data.List.Perm
import Editor.DynamicPrefixProof

namespace Anchored
open Editor Header Dynamic

private theorem decoded (f : Format) (b : ByteArray) (n i : Nat) (acc got : List WordRow)
    (read : scanWords f b n i acc = .ok got) :
    ∃ (live : List WordRow) (last : Nat), got = acc.reverse ++ live ++ [(0,last)] ∧
      (∀ j (hj : j < live.length), cellAt f b (i+j) = .ok live[j]) ∧
      cellAt f b (i+live.length) = .ok (0,last) := by
  induction n generalizing i acc with
  | zero => simp [scanWords] at read
  | succ n ih =>
    cases c : cellAt f b i with
    | error e => simp [scanWords,c,bind,Except.bind] at read
    | ok row =>
      obtain ⟨tag,value⟩ := row
      by_cases hz : tag = 0
      · subst tag
        exact ⟨[], value, by simpa [scanWords,c,bind,Except.bind,pure,Except.pure,eq_comm] using read,
          by simp, by simpa using c⟩
      · simp [scanWords,c,bind,Except.bind,hz] at read
        obtain ⟨live,last,h,steps,stop⟩ := ih _ _ read
        refine ⟨(tag,value)::live,last,by simpa [List.append_assoc] using h,?_,?_⟩
        · intro j hj
          cases j with
          | zero => simpa using c
          | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using steps j (by simpa using hj)
        · simpa [Nat.add_assoc,Nat.add_comm 1] using stop

/-- The tagged word at the exact stopping index matters. Its operand is immaterial. -/
theorem stopAt {f : Format} {b : ByteArray} {n k : Nat} {rows : List WordRow}
    (size : b.size = n*(2*f.width)) (read : wordsIn f b = .ok rows) (len : rows.length = k+1) :
    ∃ value, cellAt f b k = .ok (0,value) := by
  rw [words_of_scan _ _ _ size] at read
  obtain ⟨live,value,rfl,_,stop⟩ := decoded _ _ _ _ _ _ read
  have eq : live.length = k := by simpa using len
  exact ⟨value,by simpa [eq] using stop⟩

/-- A stopped table whose reader admits only the enrolled tags must end before a
    cell carrying a foreign tag. This bounds all supersets of the required tag
    multiset, irrespective of row order, extra permitted rows and operands. -/
theorem capacity {f : Format} {b : ByteArray} {n k : Nat} {rows : List WordRow}
    {required allowed : List Nat}
    (size : b.size = n*(2*f.width)) (read : wordsIn f b = .ok rows)
    (barrier : ∀ r, cellAt f b k = .ok r → r.1 ∉ allowed)
    (admitted : ∀ r ∈ rows, r.1 ∈ allowed)
    (retain : List.Subperm required (rows.map Prod.fst)) : required.length ≤ k := by
  have enough := retain.length_le
  rw [List.length_map] at enough
  rw [words_of_scan _ _ _ size] at read
  obtain ⟨live,last,h,cells,stop⟩ := decoded _ _ _ _ _ _ read
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at h cells stop
  subst rows
  by_cases fits : required.length ≤ k
  · exact fits
  have bound : k ≤ live.length := by simp at enough; omega
  exfalso
  by_cases inside : k < live.length
  · exact barrier _ (cells k inside) (admitted _ (List.mem_append_left _ (List.getElem_mem ..)))
  · have eq := Nat.le_antisymm bound (Nat.le_of_not_gt inside)
    exact barrier _ (by simpa [eq] using stop) (admitted _ (by simp))

/-- A DEBUG operand anchored at its old address fixes the cell alignment. Every earlier
    active base then overlays the two array words just below the compiled root. -/
theorem earlierRead (see : WordRow → α) {wanted : α} {f : Format} {b : ByteArray}
    {n base root oldDebug d : Nat} {rows : List WordRow} (wide : f.width = 8)
    (size : b.size = n*(2*f.width)) (read : wordsIn f b = .ok rows)
    (debug : base+(2*f.width)*d+f.width = root+16*oldDebug+8) (inside : d < rows.length)
    (earlier : base < root) (fixed : ∀ j, base+(2*f.width)*j+16 = root →
      ∀ r, cellAt f b j = .ok r → see r = wanted) : wanted ∈ rows.map see := by
  rw [words_of_scan _ _ _ size] at read
  obtain ⟨live,v,rfl,cells,_⟩ := decoded _ _ _ _ _ _ read
  simp at inside
  rw [wide] at debug fixed
  have hj : d-oldDebug-1 < live.length := by omega
  exact List.mem_map.mpr ⟨live[d-oldDebug-1], by simp, fixed (d-oldDebug-1) (by omega) _ (by simpa using cells _ hj)⟩

/-- Remaining active origins for a directly published, fixed DEBUG operand. -/
def origins (root oldDebug : Nat) : List Nat :=
  (List.range (oldDebug+1)).map fun j => root+16*j

theorem mem_origins {base root oldDebug d : Nat}
    (debug : base+16*d+8 = root+16*oldDebug+8) (later : root ≤ base) :
    base ∈ origins root oldDebug := by
  exact List.mem_map.mpr ⟨oldDebug-d,List.mem_range.mpr (by omega),by omega⟩

theorem no_origin {ok : Nat → Bool} {root oldDebug : Nat}
    (none : (origins root oldDebug).find? ok = .none) {base d : Nat}
    (debug : base+16*d+8 = root+16*oldDebug+8) (later : root ≤ base) : ¬ ok base :=
  List.find?_eq_none.mp none _ (mem_origins debug later)

end Anchored
