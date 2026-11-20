import RewriteRange
import StringReads
open Patchelf.Elf Patchelf.Research.VerdefPath

namespace DirectFitting
theorem rewrittenName (src request visible : ByteArray) (stop : Nat)
    (bound : stop < src.size) (fit : request.size ≤ stop)
    (wire : (StringTable.mk (request.push 0)).lookup 0 = some visible) :
    (StringTable.mk (rewritePathRange src 0 stop request)).lookup 0 = some visible := by
  have room := (lookup_support wire).1
  simp only [Nat.zero_add,ByteArray.size_push] at room
  apply lookup_replay wire
  · rw [rewrite_size src request 0 stop (by omega) bound (by omega)]
    omega
  · intro j _ tail
    rw [rewrite_byte src request 0 stop j (by omega) bound (by omega)]
    have eq : (request.push 0)[j]? = (request.data.push 0)[j]? := rfl
    rw [eq,Array.getElem?_push]
    split <;> simp_all
    have live : j < request.size := by omega
    simp [live,Nat.ne_of_lt live]
    rfl
#print axioms rewrittenName
end DirectFitting
