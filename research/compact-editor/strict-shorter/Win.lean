import Editor.Header
open Editor
theorem word_window (src : ByteArray) (p w : Nat) (ok : p+w≤src.size) (be : Bool) :
    Header.word src p w be = Header.word (src.extract p (p+w)) 0 w be := by
  have sz : (src.extract p (p+w)).size = w := by simp [ByteArray.size_extract,Nat.min_eq_left ok]
  simp [Header.word,sz,Nat.not_lt_of_ge ok]
  rw [← List.foldl_attach (l := List.range' 0 w), ← List.foldl_attach (l := List.range' 0 w) (f := fun acc i => acc*256+(src.extract p (p+w))[if be = true then i else w-1-i]!.toNat)]
  congr 2
  funext _ i
  have hi := (List.mem_range'_1.mp i.property).2
  let k := if be then i.val else w-1-i.val
  have hk : k < w := by dsimp [k]; split <;> omega
  change _ + src[p+k]!.toNat = _ + (src.extract p (p+w))[k]!.toNat
  rw [getElem!_pos src (p+k) (by omega),getElem!_pos _ k (by omega),ByteArray.getElem_extract]
