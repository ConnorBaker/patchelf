import Editor.DynamicPrefixProof
import Init.Data.List.Perm

open Editor Editor.Header Editor.Dynamic

namespace FirstPathCapacity

private theorem scanBound (f : Format) (data : ByteArray) (n i : Nat) (acc got : List WordRow)
    (h : scanWords f data n i acc = .ok got) : got.length ≤ acc.length + n := by
  induction n generalizing i acc with
  | zero => simp [scanWords] at h
  | succ n ih =>
    rw [scanWords] at h
    cases c : cellAt f data i with
    | error e => simp [c,bind,Except.bind] at h
    | ok row =>
      simp only [c,bind,Except.bind] at h
      split at h
      · simp only [pure,Except.pure,Except.ok.injEq] at h
        simp [←h]
      · have := ih _ _ h
        simp only [List.length_cons] at this
        omega

/-- Any strict table retaining these original tags and admitting a new tag needs
    another whole cell. This permits reordering and places no condition on operands. -/
theorem needsCell (f : Format) (data : ByteArray) (capacity tag : Nat) (tags : List Nat) (rows : List WordRow)
    (size : data.size = capacity * (2 * f.width)) (got : wordsIn f data = .ok rows)
    (distinct : tags.Nodup) (absent : tag ∉ tags)
    (retains : tags ⊆ rows.map Prod.fst) (inserted : tag ∈ rows.map Prod.fst) :
    tags.length + 1 ≤ capacity := by
  rw [words_of_scan _ _ _ size] at got
  have h := (List.nodup_cons.mpr ⟨absent,distinct⟩).length_le_of_subset (List.cons_subset.mpr ⟨inserted,retains⟩)
  have fuel := scanBound _ _ _ _ _ _ got
  simp only [List.length_map,List.length_cons] at h
  exact Nat.le_trans h (by simpa using fuel)

end FirstPathCapacity

#print axioms FirstPathCapacity.needsCell
