import RewriteRange
import StringReads
namespace Patchelf.Research.FreshPath
open Elf VerdefPath

/-- Examine each byte up to and including the source spelling's first NUL. -/
def NameAgreement (pool request : ByteArray) (lo hi index : Nat) (name : ByteArray) : Prop :=
  ∀ k : Fin (name.size+1), let j := index+k.val
    (if lo+request.size = j then some 0
     else if lo ≤ j ∧ j < lo+request.size then request[j-lo]?
     else if lo ≤ j ∧ j < hi then some 88 else pool[j]?) = pool[j]?

instance (pool request : ByteArray) (lo hi index : Nat) (name : ByteArray) :
    Decidable (NameAgreement pool request lo hi index name) := by
  unfold NameAgreement
  infer_instance

theorem agree_of_disjoint (fit : request.size ≤ hi-lo) (ordered : lo ≤ hi)
    (disjoint : index+name.size < lo ∨ hi < index) : NameAgreement pool request lo hi index name := by
  intro k
  have live := k.isLt
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem rewrite_keeps_name (seen : (StringTable.mk pool).lookup index = some name)
    (ordered : lo ≤ hi) (bound : hi < pool.size) (fit : request.size ≤ hi-lo)
    (agree : NameAgreement pool request lo hi index name) :
    (StringTable.mk (rewritePathRange pool lo hi request)).lookup index = some name := by
  apply lookup_replay seen
  · rw [rewrite_size _ _ _ _ ordered bound fit]
    exact (lookup_support seen).1
  · intro j lower upper
    rw [rewrite_byte _ _ _ _ _ ordered bound fit]
    simpa only [Nat.add_sub_of_le lower] using agree ⟨j-index,by omega⟩

theorem rewrite_keeps_name_iff (seen : (StringTable.mk pool).lookup index = some name)
    (ordered : lo ≤ hi) (bound : hi < pool.size) (fit : request.size ≤ hi-lo) :
    (StringTable.mk (rewritePathRange pool lo hi request)).lookup index = some name ↔
      NameAgreement pool request lo hi index name := by
  refine ⟨?_,rewrite_keeps_name seen ordered bound fit⟩
  intro kept k
  obtain ⟨pa,za,wa,_⟩ := lookup_support seen
  obtain ⟨pb,zb,wb,_⟩ := lookup_support kept
  let dst := rewritePathRange pool lo hi request
  change _ = pool[index+k.val]?
  rw [←rewrite_byte pool request lo hi (index+k.val) ordered bound fit]
  by_cases live : k.val < name.size
  · have x := (ByteArray.extract_eq_extract_iff_getElem (Nat.le_of_lt pb) (Nat.le_of_lt pa)).mp
      (wb.symm.trans wa) k.val live
    rw [getElem?_pos dst (index+k.val) (by dsimp [dst]; omega), getElem?_pos pool (index+k.val) (by omega)]
    exact congrArg some x
  · have endPos : k.val = name.size := by have h := k.isLt; omega
    rw [endPos,za,zb]

end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.rewrite_keeps_name_iff
