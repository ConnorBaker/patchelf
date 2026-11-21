import SlotName
open Patchelf.Elf Patchelf.Research.VerdefPath
namespace MipsStationary
theorem stored_prefix (pool req : ByteArray) (i n : Nat) (bound : i+n < pool.size)
    (fit : req.size ≤ n) :
    (rewritePathRange pool i (i+n) req).extract i (i+req.size+1) = req.push 0 := by
  let b := rewritePathRange pool i (i+n) req
  have sz : b.size = pool.size := rewrite_size _ _ _ _ (by omega) bound (by omega)
  apply ByteArray.ext_getElem
  · change (b.extract _ _).size = _
    simp only [ByteArray.size_extract,ByteArray.size_push,sz,Nat.min_eq_left (by omega : i+req.size+1 ≤ pool.size)]
    omega
  · intro k h h'
    rw [ByteArray.getElem_extract]
    have inb : i+k < b.size := ByteArray.getElem_extract_aux h
    by_cases live : k < req.size
    · have same := rewrite_fresh pool req i (i+n) k (by omega) bound (by omega) live
      change b[i+k]? = req[k]? at same
      rw [getElem?_pos b _ inb,getElem?_pos req _ live] at same
      exact (Option.some.inj same).trans (Array.getElem_push_lt (xs := req.data) (x := 0) live).symm
    · have stop : k = req.size := by simp only [ByteArray.size_push] at h'; omega
      subst k
      have same := rewrite_nul pool req i (i+n) (by omega) bound (by omega)
      change b[i+req.size]? = some 0 at same
      rw [getElem?_pos b _ inb] at same
      exact (Option.some.inj same).trans (Array.getElem_push_eq (xs := req.data) (x := 0)).symm
end MipsStationary
