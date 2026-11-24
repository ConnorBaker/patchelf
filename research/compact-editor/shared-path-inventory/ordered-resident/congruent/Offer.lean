import Editor.StringPool

namespace StringIndex

/-- A supplied congruent index and enough backing bytes give a terminated spelling
    there, retaining every previously readable string and the selected index residue. -/
theorem extension (pool spelling : ByteArray) (index old period capacity : Nat)
    (past : pool.size ≤ index) (fit : index + spelling.size + 1 ≤ capacity)
    (residue : index % period = old % period) (clean : 0 ∉ spelling.data) :
    let padding : ByteArray := ⟨Array.replicate (index-pool.size) 0⟩
    let out := pool ++ padding ++ spelling.push 0
    out.size ≤ capacity ∧ index % period = old % period ∧
      Editor.StringPool.lookup out index = .ok spelling ∧
      ∀ i n, Editor.StringPool.lookup pool i = .ok n → Editor.StringPool.lookup out i = .ok n := by
  let padding : ByteArray := ⟨Array.replicate (index-pool.size) 0⟩
  have padded : (pool ++ padding).size = index := by
    rw [ByteArray.size_append]
    have len : padding.size = index-pool.size := Array.size_replicate
    omega
  refine ⟨?_,residue,?_,?_⟩
  · change ((pool ++ padding) ++ spelling.push 0).size ≤ capacity
    rw [ByteArray.size_append,ByteArray.size_push,padded]; omega
  · simpa only [padded] using Editor.StringPool.allocated (pool ++ padding) spelling clean
  · intro i n read
    exact Editor.StringPool.retained (pool ++ padding) (spelling.push 0)
      (Editor.StringPool.retained pool padding read)

#print axioms extension
end StringIndex
