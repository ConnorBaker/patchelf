import Editor.Header
namespace Editor.Header

/-- Writes to the original file prefix preserve the new trailing allocation. -/
theorem eof_bytes (src pool : ByteArray) (ws : Writes)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) :
    (Area.mk src.size pool.size).bytes (emit src ((src.size,pool)::ws)) = pool := by
  have first : pool.copySlice 0 src src.size pool.size = src++pool := by
    simp [ByteArray.copySlice_eq_append]
  change (Area.mk src.size pool.size).bytes (emit (pool.copySlice 0 src src.size pool.size) ws) = pool
  rw [first]
  let a := Area.mk src.size pool.size
  have frame (b : ByteArray) (later : Writes) (bound : a.stop ≤ b.size)
      (away : ∀ w ∈ later, w.1+w.2.size ≤ a.pos) : a.bytes (emit b later) = a.bytes b := by
    induction later generalizing b with
    | nil => rfl
    | cons w ws ih =>
      obtain ⟨pre,old,post,start,len,file,write⟩ := splitWrite b w.2 w.1 (by have := away w (.head _); unfold Area.stop at bound; omega)
      change a.bytes (emit (w.2.copySlice 0 b w.1 w.2.size) ws) = a.bytes b
      rw [←write]
      have size : (pre++w.2++post).size = b.size := by rw [←file]; simp [len]
      have step := ih _ (size ▸ bound) (fun x hx => away x (.tail _ hx))
      exact step.trans (file ▸ a.bytes_replace pre old w.2 post len.symm (.inr (by rw [start,len]; exact away _ (.head _))))
  apply (frame (src++pool) ws (by simp [a,Area.stop]) bounded).trans
  exact ByteArray.extract_append_eq_right rfl (by simp [a,Area.stop])
end Editor.Header
