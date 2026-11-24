import Editor.StringPool

namespace Editor.StringPool

/-- Observing one later zero suffices for the actual string lookup to succeed. -/
theorem readableBeforeZero (pool : ByteArray) (i z : Nat)
    (before : i ≤ z) (term : pool[z]? = some 0) : ∃ name, lookup pool i = .ok name := by
  have found : (pool.findIdx? (· == 0) i).isSome := by
    change (ByteArray.findIdx?.loop pool (· == 0) i).isSome
    fun_induction ByteArray.findIdx?.loop with
    | case1 => rfl
    | case2 j hj nz ih =>
      apply ih
      by_cases eq : j = z
      · subst z; rw [getElem?_pos pool j hj] at term
        simp [Option.some.inj term] at nz
      · omega
    | case3 j h =>
      have bound : z < pool.size := by
        by_cases hz : z < pool.size
        · exact hz
        · simp [getElem?_neg pool z hz] at term
      omega
  obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp found
  exact ⟨pool.extract i k,by simp [lookup,eq]⟩

theorem lookup_inNamedPool (src : ByteArray) (off len i : Nat) (fits : off + len ≤ src.size)
    (iIn : i < len) (term : src[off + len - 1]? = some 0) :
    ∃ name, lookup (src.extract off (off+len)) i = .ok name := by
  apply readableBeforeZero _ _ (len-1) (by omega)
  have room : len-1 < (src.extract off (off+len)).size := by
    rw [ByteArray.size_extract, Nat.min_eq_left fits]; omega
  rw [getElem?_pos (src.extract off (off+len)) (len-1) room,ByteArray.getElem_extract]
  have address : off+(len-1) = off+len-1 := by omega
  rw [← address,getElem?_pos src (off+(len-1)) (by omega)] at term
  exact term

end Editor.StringPool
