import Placement
import Installed
namespace Editor.I386Placement
open Header Dynamic

private theorem size_zeros (n : Nat) : (ByteArray.mk (Array.replicate n 0)).size = n := by
  simp [ByteArray.size]

theorem groupedPayload (src payload table : ByteArray) (num : Nat) (loads : List Entry) (f : Format)
    (root size field off pad segOff segVa delta bytes align : Nat)
    (fit : src.size ≤ segOff) (containsTable : pad + size ≤ delta) :
    (Area.mk (segOff+delta) payload.size).bytes (emit src
      (placedPayload src.size num loads f payload table root size field true off pad segOff segVa delta bytes align).2.2)
        = payload := by
  unfold placedPayload
  dsimp only
  generalize (List.find? _ loads).map _ = whereTo
  generalize emit ⟨Array.replicate _ 0⟩ _ = segment
  generalize (table.extract _ _ ++ segment ++ table.extract _ _) = next
  let zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
  let head := zeros (segOff-src.size) ++ next.copySlice 0 (zeros delta) pad size
  have len : src.size+head.size = segOff+delta := by
    simp only [head,zeros,ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,size_zeros,Array.size_replicate,ByteArray.size_data]
    omega
  have law := WindowFile.installed_pool src head payload src.size
    [f.putWord 0 field off,(f.pick 44 56,f.encode (num+1) 2)] [] (Nat.le_refl _) (by simp)
  rw [len] at law
  exact law

theorem afterGroup (src payload : ByteArray) (hs : src.size = 7328) :
    (Area.mk 8480 payload.size).bytes (emit src (plan src payload).2.2) = payload :=
  groupedPayload src payload (table src) 8 loads fmt 52 288 28 8192 0 8192 134520832 288 (288+payload.size) 4096
    (by omega) (Nat.le_refl _)
end Editor.I386Placement
