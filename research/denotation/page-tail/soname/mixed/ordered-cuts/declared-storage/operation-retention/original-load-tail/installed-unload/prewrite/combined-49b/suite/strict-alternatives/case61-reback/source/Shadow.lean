import SeedBytes
import License
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ClassWrites
namespace Reback
def paint (f : Format) (w : Span) (value : Nat) (prior : Demands) (pos : Nat) : Option UInt8 :=
  if w.pos ≤ pos ∧ pos < w.pos+w.len then some ((value >>> (8*f.digit w.len (pos-w.pos))).toUInt8)
  else prior pos

def shadowPut (f : Format) (size : Nat) (prior : Demands) (s : Schema) (p : Nat)
    (k : Slot) (value : Nat) : Except String Demands := do
  let w := s.locate k p
  need (0 < w.len && w.within size && value < 256^w.len) "reback scalar does not fit"
  return paint f w value prior

def shadow (g : Geometry) (src raw : ByteArray) (force : Bool) :=
  writeWith src raw force g (seedByte g src raw)
    (shadowPut g.v.format (src.size+g.shift+(livePool g src raw).size))

private theorem paint_step (f : Format) (size : Nat) (q : Demands) (b : ByteArray) (s p k n)
    (h : b.size = size ∧ ∀ i, b[i]? = q i) :
    Sim (fun q (out : ByteArray) => out.size=size ∧ ∀ i, out[i]? = q i)
      (shadowPut f size q s p k n) (f.put b s p k n) := by
  intro q' ok
  unfold shadowPut need at ok; dsimp only at ok
  split at ok <;> rename_i valid
  case isFalse => simp [bind,Except.bind] at ok
  simp only [pure_bind] at ok
  cases ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,Span.within] at valid
  have fit : Fits s p b.size k n := by unfold Fits; rw [h.1]; exact ⟨valid.1.1,valid.1.2,valid.2⟩
  obtain ⟨out,write,sz,_,digits,frame⟩ := scalar f b s p k n fit
  refine ⟨out,write,sz.trans h.1,?_⟩
  intro pos
  unfold paint
  split <;> rename_i m
  · let w := s.locate k p
    let i := f.digit w.len (pos-w.pos)
    have hi : i < w.len := by dsimp [i,w,Format.digit]; split <;> omega
    have ix : w.pos+f.digit w.len i=pos := by dsimp [i,w,Format.digit]; split <;> omega
    have same : out[w.pos+f.digit w.len i]? = some (n >>> (8*i)).toUInt8 := digits i hi
    rw [ix] at same
    exact same
  · exact (frame pos (by omega)).trans (h.2 pos)

theorem shadow_exact (room : Room g src) (raw : ByteArray) (force : Bool) (q : Demands)
    (predicted : shadow g src raw force = .ok q) :
    ∃ out, writeWith src raw force g (seed g src raw) g.v.format.put = .ok out ∧
      out.size = src.size+g.shift+(livePool g src raw).size ∧ ∀ i, out[i]? = q i :=
  uniform src raw force g _ _ _ _ (fun q (b : ByteArray) => b.size = _ ∧ ∀ i, b[i]? = q i)
    ⟨seedSize room raw,byte_seed room raw⟩ (fun q b s p k n h => paint_step _ _ q b s p k n h) q predicted
end Reback
