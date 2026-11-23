import Installed
namespace Editor.Header

theorem eof_bytes (src pool : ByteArray) (ws : Writes) (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) :
    (Area.mk src.size pool.size).bytes (emit src ((src.size,pool)::ws)) = pool := by
  simpa only [List.nil_append,Nat.add_zero,Nat.zero_add,ByteArray.extract_zero_size] using
    WindowFile.installedSlice src pool src.size 0 pool.size [] ws (Nat.le_refl _) (by simp)
      (fun w hw => .inr (by simpa using bounded w hw))
end Editor.Header
