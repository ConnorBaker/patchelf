import OriginalPlace
import Editor.DynamicWire
namespace Joint
open Editor Header Dynamic
theorem installed (src payload table : ByteArray) (n rows : Nat) (header : 58 ≤ src.size) (extent : src.size ≤ 262144) :
    (Area.mk (262144+n) payload.size).bytes (emit src [(32,f.encode 262144 8),(56,f.encode rows 2),
        (src.size,zeros (262144-src.size) ++ table.copySlice 0 (zeros n) 0 n ++ payload)]) = payload := by
  let head := emit src [(32,f.encode 262144 8),(56,f.encode rows 2)]
  let lead := zeros (262144-src.size) ++ table.copySlice 0 (zeros n) 0 n
  have length : head.size = src.size := by
    simp [head,emit,ByteArray.copySlice_eq_append,ByteArray.size_extract,encode_size]; omega
  have z (i : Nat) : (ByteArray.mk (Array.replicate i 0)).size = i := by simp [ByteArray.size]
  have space : head.size+lead.size = 262144+n := by
    simp only [length,lead,ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,
      zeros,z,ByteArray.size_data,Array.size_replicate,Nat.zero_add,Nat.sub_zero]
    omega
  have append (a b : ByteArray) : b.copySlice 0 a a.size b.size = a ++ b := by
    simp [ByteArray.copySlice_eq_append]
  change _ = _
  rw [show emit src [(32,f.encode 262144 8),(56,f.encode rows 2),(src.size,zeros (262144-src.size) ++
      table.copySlice 0 (zeros n) 0 n ++ payload)] = (lead++payload).copySlice 0 head src.size (lead++payload).size by
    simp only [lead,head,emit,List.foldl_cons,List.foldl_nil,ByteArray.append_assoc]]
  rw [←length,append,←ByteArray.append_assoc]
  apply ByteArray.extract_append_eq_right <;> simp [Area.stop,space]
theorem oldPermissions (src tail : ByteArray) (rs : List Area) (words : Writes)
    (inside : ∀ a ∈ rs, a.stop ≤ src.size) :
    preserves src rs (words ++ [(src.size,tail)]) = preserves src rs words := by
  have clear (a : Area) (h : a ∈ rs) :
      max src.size a.pos ≥ min (src.size+tail.size) a.stop := by have := inside a h; omega
  simp [preserves]; intro _ a h; exact Or.inl (clear a h)
end Joint
