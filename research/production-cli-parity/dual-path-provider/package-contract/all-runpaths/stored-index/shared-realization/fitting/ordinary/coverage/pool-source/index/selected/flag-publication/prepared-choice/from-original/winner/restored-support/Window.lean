import OneHole
open Patchelf Elf FileTrailer
namespace Restored
def Apart (r : Interval) (pos len : Nat) := len=0 ∨ pos+len≤r.start ∨ r.stop≤pos
instance : Decidable (Apart r p n) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem window (g : CopyAt src body r) (free : Apart r p n) :
    (patched src body r).extract p (p+n)=body.extract p (p+n) := by
  obtain ⟨ord,hs,hb⟩ := g
  have form : patched src body r =
      body.extract 0 r.start ++ src.extract r.start r.stop ++ body.extract r.stop body.size := by
    simp only [patched,ByteArray.copySlice_eq_append,ByteArray.size_data]
    congr 3 <;> omega
  rcases free with zero | left | right
  · simp [zero]
  · rw [form]
    simp only [ByteArray.extract_append,ByteArray.size_append,ByteArray.size_extract]
    have l : min r.start body.size=r.start := by omega
    simp only [l,Nat.sub_zero,Nat.sub_eq_zero_of_le (show p+n≤r.start by omega),
      Nat.sub_eq_zero_of_le (show p≤r.start by omega)]
    simp [ByteArray.extract_extract,show p+n≤r.start by omega,
      show p≤r.start+(min r.stop src.size-r.start) by omega,
      show p+n≤r.start+(min r.stop src.size-r.start) by omega]
  · rw [form]
    simp only [ByteArray.extract_append,ByteArray.size_append,ByteArray.size_extract]
    have x : min r.start body.size-0=r.start := by omega
    have y : min r.stop src.size-r.start=r.stop-r.start := by omega
    rw [x,y]
    have z : r.start+(r.stop-r.start)=r.stop := by omega
    rw [z]
    simp [ByteArray.extract_extract,right,show r.start≤p by omega]
    have a : body.extract p (min (p+n) r.start) = {} := ByteArray.extract_eq_empty_iff.mpr (by omega)
    have b : src.extract p (min (r.start+(p+n-r.start)) r.stop) = {} := ByteArray.extract_eq_empty_iff.mpr (by omega)
    rw [a,b]
    have stop : r.stop + (p+n-r.stop) = p+n := by omega
    simp [stop]
    apply ByteArray.ext_getElem
    · simp [Nat.min_assoc]
    · intro i hi hj
      simp only [ByteArray.getElem_extract]
end Restored
