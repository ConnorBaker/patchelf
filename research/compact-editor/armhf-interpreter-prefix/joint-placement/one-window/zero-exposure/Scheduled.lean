import Installed
open Editor.Header WindowFile

private theorem read_one (b : ByteArray) (i : Nat) : (b.extract i (i+1)).data[0]? = b.data[i]? := by
  simp only [ByteArray.data_extract,Array.getElem?_extract,Nat.add_zero,ByteArray.size_data]
  split <;> rename_i h
  · rfl
  · exact (getElem?_neg _ _ (by simpa using (show ¬i < b.size by omega))).symm

/-- A constructed zero interval can follow a copied prefix inside the actual allocated
    block. Later assignments must leave the subscribed byte alone. -/
theorem written_zero (src copied payload : ByteArray) (base gap j : Nat) (before after : Writes)
    (fits : base ≤ (before.foldl put (original src)).len) (inside : j < gap)
    (apart : ∀ w ∈ after, base+copied.size+j+1 ≤ w.1 ∨ w.1+w.2.size ≤ base+copied.size+j) :
    let raw := copied ++ ⟨Array.replicate gap 0⟩ ++ payload
    (emit src (before++(base,raw)::after)).data[base+copied.size+j]? = some 0 := by
  let raw := copied ++ (ByteArray.mk (Array.replicate gap 0)) ++ payload
  have z : (ByteArray.mk (Array.replicate gap 0)).size = gap := Array.size_replicate
  have frame := installedSlice src raw base (copied.size+j) 1 before after fits (by simp [raw,z]; omega)
    (by simpa [Nat.add_assoc] using apart)
  have byte := congrArg (fun b : ByteArray => b.data[0]?) frame
  simp only [Area.bytes,Area.stop,read_one] at byte
  dsimp only; rw [Nat.add_assoc base,byte]
  simp [raw,Array.getElem?_append,inside]
