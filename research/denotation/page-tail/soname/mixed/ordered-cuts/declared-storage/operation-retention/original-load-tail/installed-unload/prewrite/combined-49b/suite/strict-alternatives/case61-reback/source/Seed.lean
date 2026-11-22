import Geometry
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback

private theorem dataRead (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := rfl
theorem sizeBlank (n : Nat) : (blank n).size = n := by simp [blank,ByteArray.size]
theorem erase_size {old b : ByteArray} {i : Nat} (hi : i+old.size+1 ≤ b.size) :
    (erase old b i).size = b.size := by
  simp only [erase,ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,ByteArray.size_data,sizeBlank]
  omega

private theorem cleared {old b : ByteArray} {at_ i : Nat} (hi : at_+old.size+1 ≤ b.size)
    (left : at_ ≤ i) (right : i < at_+old.size+1) : (erase old b at_)[i]? = some 0 := by
  have bound : i < (erase old b at_).size := by rw [erase_size hi]; omega
  rw [getElem?_pos (erase old b at_) i bound]
  congr 1
  simp only [erase,ByteArray.copySlice_eq_append,ByteArray.getElem_eq_getElem_data,
    ByteArray.data_append,ByteArray.data_extract,Array.getElem_append,Array.getElem_extract,
    Array.size_append,Array.size_extract,ByteArray.size_data,sizeBlank]
  simp [blank] at *
  grind

theorem rightRead (a b : ByteArray) (i : Nat) (left : a.size ≤ i) :
    (a++b)[i]? = b[i-a.size]? := by
  simp only [dataRead,ByteArray.data_append,Array.getElem?_append,ByteArray.size_data]
  simp [Nat.not_lt.mpr left]
theorem leftRead (a b : ByteArray) (i : Nat) (left : i < a.size) :
    (a++b)[i]? = a[i]? := by
  simp only [dataRead,ByteArray.data_append,Array.getElem?_append,ByteArray.size_data]
  simp [left]

structure Room (g : Geometry) (src : ByteArray) : Prop where
  terminal : g.load.pos + g.load.len = src.size
  separate : g.load.len ≤ g.shift
  erasure : g.pool.file.pos+g.index+g.old.size+1 ≤ src.size

theorem loadSize (room : Room g src) : (g.load.bytes src).size=g.load.len := by
  simp [Span.bytes,ByteArray.size_extract]; have := room.terminal; omega

theorem seedSize (room : Room g src) (raw : ByteArray) :
    (seed g src raw).size = src.size + g.shift + (livePool g src raw).size := by
  simp only [seed,ByteArray.size_append,erase_size room.erasure,loadSize room,sizeBlank]
  have := room.separate; omega

theorem seed_copy (room : Room g src) (raw : ByteArray) (p : Nat)
    (lo : g.load.pos ≤ p) (hi : p < src.size) :
    (seed g src raw)[p+g.shift]? = src[p]? := by
  have end_ := room.terminal
  have gap := room.separate
  unfold seed
  rw [leftRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank,loadSize room]; omega)]
  rw [rightRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank]; omega)]
  simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank,Span.bytes]
  simp only [dataRead, ByteArray.data_extract,Array.getElem?_extract,ByteArray.size_data]
  have ix : p + g.shift - (src.size + (g.shift-g.load.len)) = p-g.load.pos := by omega
  rw [ix,if_pos (by omega)]
  rw [show g.load.pos + (p-g.load.pos) = p by omega]

theorem seed_cleared (room : Room g src) (raw : ByteArray) (p : Nat)
    (lo : g.pool.file.pos+g.index ≤ p) (hi : p < g.pool.file.pos+g.index+g.old.size+1) :
    (seed g src raw)[p]? = some 0 := by
  have lim : p < src.size := Nat.lt_of_lt_of_le hi room.erasure
  unfold seed
  repeat rw [leftRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure]; omega)]
  exact cleared room.erasure lo hi

theorem seed_pool (room : Room g src) (raw : ByteArray) (i : Nat) :
    (seed g src raw)[src.size+g.shift+i]? = (livePool g src raw)[i]? := by
  have gap := room.separate
  unfold seed
  rw [rightRead _ _ _ (by simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank,loadSize room]; omega)]
  congr 1
  simp only [ByteArray.size_append,erase_size room.erasure,sizeBlank,loadSize room]
  omega
end Reback
