import Uniform
import ScalarOnly
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ClassWrites
namespace Reback

abbrev Demands := Nat → Option UInt8
def Meets (q : Demands) (b : ByteArray) := ∀ i byte, q i = some byte → b[i]? = some byte

def license (q : Demands) (f : Format) (size : Nat) (_ : Unit) (s : Schema) (p : Nat)
    (k : Slot) (n : Nat) : Except String Unit := do
  let w := s.locate k p
  need (0 < w.len && w.within size && n < 256^w.len) "reback scalar does not fit"
  need ((List.range w.len).all fun j =>
    (q (w.pos+f.digit w.len j)).all (· == (n >>> (8*j)).toUInt8)) "conflicting reback byte"

private theorem licensed (q : Demands) (f : Format) (size : Nat) (s p k n)
    (b : ByteArray) (h : b.size = size ∧ Meets q b) :
    Sim (fun _ t => t.size = size ∧ Meets q t) (license q f size () s p k n) (f.put b s p k n) := by
  intro _ ok
  unfold license need at ok
  dsimp only at ok
  split at ok <;> rename_i valid
  case isFalse => simp [bind,Except.bind] at ok
  split at ok <;> rename_i compatible
  case isFalse => simp [bind,Except.bind,pure,Except.pure,throw] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,Span.within] at valid
  simp only [List.all_eq_true,List.mem_range] at compatible
  have fit : Fits s p b.size k n := by
    unfold Fits; rw [h.1]; exact ⟨valid.1.1,valid.1.2,valid.2⟩
  obtain ⟨out,write,sz,_,digits,frame⟩ := scalar f b s p k n fit
  refine ⟨out,write,sz.trans h.1,?_⟩
  intro pos byte demand
  let w := s.locate k p
  by_cases inside : w.pos ≤ pos ∧ pos < w.pos+w.len
  · let i := f.digit w.len (pos-w.pos)
    have hi : i < w.len := by dsimp [i,Format.digit]; split <;> omega
    have posEq : w.pos+f.digit w.len i = pos := by dsimp [i,Format.digit]; split <;> omega
    have byteEq := compatible i hi
    rw [show (s.locate k p).pos + f.digit (s.locate k p).len i = pos from posEq,demand] at byteEq
    have same : byte = (n >>> (8*i)).toUInt8 := by simpa [Option.all] using byteEq
    rw [←posEq,same]
    exact digits i hi
  · have outside : pos < w.pos ∨ w.pos+w.len ≤ pos := by omega
    exact (frame pos outside).trans (h.2 pos byte demand)

theorem materialize (src raw : ByteArray) (force : Bool) (g : Geometry) (size : Nat) (q : Demands)
    (bound : (seed g src raw).size = size) (base : Meets q (seed g src raw))
    (fields : writeWith src raw force g () (license q g.v.format size) = .ok ()) :
    ∃ out, writeWith src raw force g (seed g src raw) g.v.format.put = .ok out ∧
      out.size = size ∧ Meets q out :=
  uniform src raw force g () _ _ _ (fun _ b => b.size = size ∧ Meets q b) ⟨bound,base⟩
    (fun _ b s p k n h => licensed q _ size s p k n b h) () fields
end Reback
