import Seed
open Patchelf.Elf.ClassView
namespace Reback
def seedByte (g : Geometry) (src raw : ByteArray) (i : Nat) : Option UInt8 :=
  if i < src.size then
    if g.pool.file.pos+g.index ≤ i ∧ i < g.pool.file.pos+g.index+g.old.size+1 then some 0 else src[i]?
  else if i < g.load.pos+g.shift then some 0
  else if i < src.size+g.shift then src[i-g.shift]?
  else (livePool g src raw)[i-(src.size+g.shift)]?
private theorem erase_other {old b : ByteArray} {p i : Nat} (hi : p+old.size+1 ≤ b.size)
    (present : i < b.size) (other : ¬(p ≤ i ∧ i < p+old.size+1)) : (erase old b p)[i]? = b[i]? := by
  change (erase old b p).data[i]? = b.data[i]?
  simp only [erase,ByteArray.copySlice_eq_append,ByteArray.data_append,ByteArray.data_extract,
    Array.getElem?_append,Array.getElem?_extract,Array.size_append,Array.size_extract,
    ByteArray.size_data, sizeBlank,Nat.sub_zero]
  simp only [Nat.min_self,Nat.min_eq_left (by omega : p ≤ b.size)]
  by_cases before : i < p
  · simp [before,show i < p+(old.size+1) by omega]
  · have later : p+(old.size+1) ≤ i := by omega
    simp [Nat.not_lt.mpr later,show i-(p+(old.size+1)) < b.size-(p+(old.size+1)) by omega,
      show p+(old.size+1)+(i-(p+(old.size+1))) = i by omega]

theorem byte_seed (room : Room g src) (raw : ByteArray) (i : Nat) :
    (seed g src raw)[i]? = seedByte g src raw i := by
  unfold seedByte
  split <;> rename_i pre
  · split <;> rename_i marked
    · exact seed_cleared room raw _ marked.1 marked.2
    · unfold seed
      repeat rw [leftRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure]; omega)]
      exact erase_other room.erasure pre marked
  have terminal := room.terminal
  have gap := room.separate
  split <;> rename_i padding
  · unfold seed
    repeat rw [leftRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank,loadSize room]; omega)]
    rw [rightRead _ _ _ (by rw [erase_size room.erasure]; omega), erase_size room.erasure]
    change (Array.replicate (g.shift-g.load.len) (0 : UInt8))[i-src.size]? = _
    simp [show i-src.size<g.shift-g.load.len by omega]
  split <;> rename_i copied
  · rw [←seed_copy room raw (i-g.shift) (by omega) (by omega)]
    congr 1; omega
  · rw [←seed_pool room raw (i-(src.size+g.shift))]
    congr 1; omega
end Reback
