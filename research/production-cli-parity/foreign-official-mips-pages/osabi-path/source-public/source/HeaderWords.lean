import Header
import ModeObjectValues
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck

def words (code : UInt8) : Words := [(⟨7,1⟩,⟨#[code]⟩)]

theorem emit_header (src : ByteArray) (code : UInt8) (fit : 7 < src.size) :
    emit src (words code) = src.set! 7 code := by
  apply ByteArray.ext_getElem
  · simp only [emit_size,ByteArray.set!]
    change src.data.size = (src.data.set! 7 code).size
    simp
  · intro i hi hj
    have eq := OsAbiCheck.assigned src code fit i
    rw [getElem?_pos (src.set! 7 code) i hj] at eq
    apply Option.some.inj
    rw [eq]
    simp only [words,emit,List.foldr_cons,List.foldr_nil,oneCopy,
      ByteArray.copySlice_eq_append]
    simp only [ByteArray.getElem_eq_getElem_data,ByteArray.data_append,
      ByteArray.data_extract,Array.getElem_append,Array.getElem_extract,
      Array.size_append,Array.size_extract,ByteArray.size_data]
    have hh : i < src.size := by simpa only [emit_size] using hi
    have singleton : (#[code] : Array UInt8).size = 1 := rfl
    simp only [ByteArray.size,singleton,Nat.zero_add,
      Nat.sub_zero] at *
    have l : min 7 src.data.size = 7 := Nat.min_eq_left (by omega)
    have r : min 1 (src.data.size-7)=1 := Nat.min_eq_left (by omega)
    simp only [l,r,Nat.min_self]
    by_cases a : i < 7
    · simp only [dif_pos (show i<7+1 by omega),dif_pos a,if_neg (show i≠7 by omega)]
      exact (getElem?_pos src i hh).symm
    · by_cases b : i = 7
      · subst i; simp
      · have gt : 8 ≤ i := by omega
        simp only [dif_neg (show ¬i<7+1 by omega),if_neg b]
        have sub : 7+1+(i-(7+1))=i := by omega
        simp only [sub]
        exact (getElem?_pos src i hh).symm


/-- The source-only payload resource applies to the real OSABI byte update. -/
def objectFrame (src : ByteArray) (code : UInt8) (v : View)
    (layers : List LoadPages) (objects : List ObjectLocation) (fit : 7 < src.size) :
    Except String (PLift (objectValues v (src.set! 7 code) layers objects =
      objectValues v src layers objects)) := do
  let ⟨frame⟩ ← ModeObjects.values src (words code) v layers objects
  return ⟨by simpa only [emit_header src code fit] using frame⟩
end OsAbiCheck
#print axioms OsAbiCheck.objectFrame
