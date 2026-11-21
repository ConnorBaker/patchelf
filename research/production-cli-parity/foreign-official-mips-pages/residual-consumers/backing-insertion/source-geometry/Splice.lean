import RoomEffect
open Patchelf.Elf.ClassView
namespace Patchelf.Research.Growth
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
theorem roomSplice (v : View) (src staged : ByteArray) (area : Span) (page : Nat) (keep : Nat→Prop)
    (size : staged.size=src.size) (old : ∀ j, keep j → staged[j]?=src[j]?)
    (cut : area.pos ≤ src.size) (g : FitsGeometry v src area page keep) :
    let d := advance v src area page
    ∃ b, makeRoom v src staged area page = .ok (d,b) ∧
      ∀ j < src.size, keep j → (splice b area.pos d)[physical area.pos d j]? = src[j]? := by
  intro d
  obtain ⟨b,made,sz,frame⟩ := makeRoom_source v src staged area page keep size g
  exact ⟨b,made,fun j hj h => (splice_byte b area.pos d j (by omega) (by omega)).trans ((frame j h).trans (old j h))⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.roomSplice
