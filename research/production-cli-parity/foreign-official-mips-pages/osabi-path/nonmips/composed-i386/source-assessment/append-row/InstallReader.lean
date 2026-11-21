import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace I386Insertion
abbrev copyPool (payload staged : ByteArray) (pos : Nat) :=
  payload.copySlice 0 staged pos payload.size

private theorem copy_eq (p b : ByteArray) (off : Nat) :
    copyPool p b off = b.extract 0 off ++ p ++ b.extract (off+p.size) b.size := by
  simp [copyPool, ByteArray.copySlice_eq_append]

theorem copied_pool (p b : ByteArray) (off : Nat) (inside : off ≤ b.size) :
    (Span.mk off p.size).bytes (copyPool p b off) = p := by
  let left := b.extract 0 off
  have sz : left.size = off := by simp [left, Nat.min_eq_left inside]
  rw [Span.bytes,copy_eq]
  change ((left ++ p) ++ _).extract off (off+p.size) = _
  rw [ByteArray.extract_append]
  have bound : (left ++ p).size = off+p.size := by simp [sz]
  simp only [bound,Nat.sub_self]
  have empty : (b.extract (off+p.size) b.size).extract (off-(off+p.size)) 0 = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.mpr (by simp)
  rw [empty,ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right sz.symm (by simp [sz])

theorem copy_size (p b : ByteArray) (off : Nat) (inside : off+p.size ≤ b.size) :
    (copyPool p b off).size = b.size := by
  rw [copy_eq]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem copy_frame (p b : ByteArray) (off i : Nat) (inside : off+p.size ≤ b.size)
    (outside : i < off ∨ off+p.size ≤ i) : (copyPool p b off)[i]? = b[i]? := by
  by_cases here : i < b.size
  · have endpos : i < (copyPool p b off).size := by simpa only [copy_size _ _ _ inside] using here
    rw [getElem?_pos (copyPool p b off) i endpos,getElem?_pos b i here]
    congr 1
    simp only [copy_eq]
    have left : (b.extract 0 off).size = off := by simp; omega
    have added : (b.extract 0 off ++ p).size = off+p.size := by simp only [ByteArray.size_append,left]
    rcases outside with lo | hi
    · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega)]
      simp [ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
      congr 1
      omega
  · have lim : ¬i < (copyPool p b off).size := by simpa only [copy_size _ _ _ inside] using here
    rw [getElem?_neg (copyPool p b off) i lim,getElem?_neg b i here]

def splice (b : ByteArray) (cut d : Nat) :=
  if d=0 then b else b.extract 0 cut ++ ByteArray.mk (Array.replicate d 0) ++ b.extract cut b.size
def physical (cut d i : Nat) := if i<cut then i else i+d
theorem splice_byte (b : ByteArray) (cut d i : Nat) (hc : cut ≤ b.size) (hi : i<b.size) :
    (splice b cut d)[physical cut d i]? = b[i]? := by
  unfold splice physical
  split
  · rename_i h; simp [h]
  · let zeros : ByteArray := ⟨Array.replicate d 0⟩
    have nz : zeros.size=d := by simp [zeros,ByteArray.size]
    let lo := b.extract 0 cut
    have low : lo.size=cut := by simp [lo,Nat.min_eq_left hc]
    let both := lo ++ zeros
    have up : both.size=cut+d := by simp [both,low,nz]
    let tail := b.extract cut b.size
    have tailLen : tail.size=b.size-cut := by simp [tail]
    change (both ++ tail)[if i < cut then i else i+d]? = _
    by_cases before : i<cut
    · rw [if_pos before,getElem?_pos _ _ (by simp only [ByteArray.size_append,up,tailLen]; omega),getElem?_pos b i hi]
      congr 1
      rw [ByteArray.getElem_append_left (by omega)]
      change (lo ++ zeros)[i] = _
      rw [ByteArray.getElem_append_left (by omega)]
      simp [lo,ByteArray.getElem_extract]
    · rw [if_neg before,getElem?_pos _ _ (by simp only [ByteArray.size_append,up,tailLen]; omega),getElem?_pos b i hi]
      congr 1
      rw [ByteArray.getElem_append_right (by omega)]
      simp only [tail,ByteArray.getElem_extract]
      congr 1
      omega

theorem read_shift (f : Format) (a b : ByteArray) (p q width : Nat)
    (same : ∀ j<width, a[p+j]?=b[q+j]?) : f.read a p width=f.read b q width := by
  simp only [Format.read,pure_bind,bind_pure]
  congr 1
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  change forIn' _ _ _ = forIn' _ _ _
  apply List.forIn'_congr rfl rfl
  intro i hi acc
  have lim : i<width := by simpa [Std.Legacy.Range.size] using hi
  have digit : f.digit width (width-1-i)<width := by unfold Format.digit; split <;> omega
  dsimp only
  rw [same _ digit]

theorem splice_size (b : ByteArray) (cut d : Nat) (inside : cut≤b.size) :
    (splice b cut d).size=b.size+d := by
  unfold splice
  split
  · rename_i h; simp [h]
  · have zeros : (ByteArray.mk (Array.replicate d 0)).size=d := by simp [ByteArray.size]
    simp only [ByteArray.size_append,ByteArray.size_extract,zeros]
    omega

theorem install_read (f : Format) (b : ByteArray) (cut d : Nat) (m : Move) (q : Span)
    (cutFits : cut≤b.size) (len : m.file.len=m.payload.size)
    (payload : m.file.pos+m.payload.size≤(splice b cut d).size)
    (inside : q.pos+q.len≤b.size)
    (side : q.pos+q.len≤cut ∨ cut≤q.pos)
    (apart : physical cut d q.pos+q.len≤m.file.pos ∨
       m.file.pos+m.payload.size≤physical cut d q.pos) :
    f.read (installMoves b cut d #[m]) (physical cut d q.pos) q.len = f.read b q.pos q.len := by
  have installed : installMoves b cut d #[m] = copyPool m.payload (splice b cut d) m.file.pos := by
    simp [installMoves,copyPool,splice]
    split <;> simp_all
  rw [installed]
  apply read_shift
  intro i hi
  have affine : physical cut d q.pos+i=physical cut d (q.pos+i) := by
    unfold physical; split <;> split <;> omega
  have separate : physical cut d q.pos+i<m.file.pos ∨
      m.file.pos+m.payload.size≤physical cut d q.pos+i := by omega
  exact (copy_frame _ _ _ _ payload separate).trans
    (affine ▸ splice_byte b cut d (q.pos+i) cutFits (by omega))
end I386Insertion
#print axioms I386Insertion.install_read
