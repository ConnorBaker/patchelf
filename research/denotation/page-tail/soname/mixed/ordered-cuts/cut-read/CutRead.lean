import Init.Data.Array.InsertIdx
import Init.Data.List.Nat.Range

namespace CutRead

/-- The paged object-byte qualifier's actual per-row choice, before encoding. -/
def atCut (keep : Array α) (row : α) (k j : Nat) :=
  if j == k then some row else keep[if j < k then j else j-1]?

theorem insert_read (keep : Array α) (row : α) (k j : Nat) (legal : k ≤ keep.size) :
    (keep.insertIdxIfInBounds k row)[j]? = atCut keep row k j := by
  rw [Array.insertIdxIfInBounds, dif_pos legal, Array.getElem?_insertIdx legal]
  by_cases e : j = k
  · subst j; simp [atCut, legal]
  · by_cases l : j < k <;> simp [atCut, e, l]

/-- Works for the actual row serializer or any independently supplied byte observer. -/
theorem byte_read (keep : Array α) (row : α) (k j lane : Nat) (legal : k ≤ keep.size)
    (encode : α → ByteArray) :
    ((keep.insertIdxIfInBounds k row)[j]?.map encode).bind (·[lane]?) =
      (atCut (keep.map encode) (encode row) k j).bind (·[lane]?) := by
  rw [insert_read keep row k j legal]
  by_cases e : j = k <;> simp [atCut, e]

/-- Moving a cut across an unobserved boundary changes none of that row's bytes. -/
theorem step (keep : Array α) (row : α) (k j : Nat) (a : j ≠ k) (b : j ≠ k+1) :
    atCut keep row (k+1) j = atCut keep row k j := by
  by_cases l : j < k
  · simp [atCut, a, b, l, show j < k+1 by omega]
  · simp [atCut, a, b, l, show ¬ j < k+1 by omega]

def accepts (keep : Array α) (row : α) (reads : List (Nat × (Option α → Bool))) (k : Nat) :=
  reads.all fun (j, observes) => observes (atCut keep row k j)

/-- A successful first-hit scan begins at zero or a breakpoint of an enrolled row. -/
theorem first_boundary (keep : Array α) (row : α) (reads : List (Nat × (Option α → Bool))) (n k : Nat)
    (found : (List.range n).find? (accepts keep row reads) = some k) :
    k = 0 ∨ ∃ r ∈ reads, k = r.1 ∨ k = r.1+1 := by
  obtain ⟨yes, _, earlier⟩ := List.find?_range_eq_some.mp found
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    apply Classical.byContradiction
    intro absent
    have prev := earlier k (Nat.lt_succ_self k)
    simp only [accepts, List.all_eq_true] at yes
    have prior : accepts keep row reads k := List.all_eq_true.mpr fun r mem => by
      have ne : r.1 ≠ k := fun h => absent ⟨r,mem,Or.inr (by omega)⟩
      have nes : r.1 ≠ k+1 := fun h => absent ⟨r,mem,Or.inl h.symm⟩
      have idem := step keep row k r.1 ne nes
      simpa only [idem] using yes r mem
    simp [prior] at prev

def sparse (keep : Array α) (row : α) (reads : List (Nat × (Option α → Bool))) (n : Nat) :=
  ((0 :: reads.flatMap (fun r => [r.1,r.1+1])).filter fun k =>
    k < n && accepts keep row reads k).min?

theorem sparse_eq (keep : Array α) (row : α) (reads : List (Nat × (Option α → Bool))) (n : Nat) :
    sparse keep row reads n = (List.range n).find? (accepts keep row reads) := by
  cases found : (List.range n).find? (accepts keep row reads) with
  | none =>
    have missing := List.find?_range_eq_none.mp found
    simp only [sparse, List.min?_eq_none_iff, List.filter_eq_nil_iff]
    intro k _ h
    obtain ⟨bound,yes⟩ := Bool.and_eq_true_iff.mp h
    exact absurd (missing k (of_decide_eq_true bound)) (by simp [yes])
  | some k =>
    obtain ⟨yes, bound, earlier⟩ := List.find?_range_eq_some.mp found
    apply List.min?_eq_some_iff.mpr
    constructor
    · simp only [List.mem_filter, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false,
        Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at *
      exact ⟨first_boundary keep row reads n k found,bound,yes⟩
    · intro j mem
      have permitted := (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).2
      by_cases hj : j < k
      · simpa [permitted] using earlier j hj
      · omega

#print axioms sparse_eq
#print axioms byte_read
#print axioms first_boundary
end CutRead
