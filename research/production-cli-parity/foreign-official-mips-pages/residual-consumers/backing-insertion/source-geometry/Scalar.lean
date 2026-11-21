import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.ClassWrites
open Elf ClassView


private abbrev digitByte (value i : Nat) := (value >>> (8*i)).toUInt8
private def paint (f : Format) (src : ByteArray) (pos width value n : Nat) :=
  (List.range n).foldl (fun b i => b.set! (pos + f.digit width i) (digitByte value i)) src

private theorem paint_zero : paint f b p w x 0 = b := rfl
private theorem paint_succ : paint f b p w x (n+1) =
    (paint f b p w x n).set! (p+f.digit w n) (digitByte x n) := by
  simp [paint,List.range_succ]

private theorem set_size (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).size = b.size := by
  cases b; simp [ByteArray.set!,ByteArray.size]

private theorem put_digit (f : Format) (b : ByteArray) (s : Schema) (base : Nat)
    (slot : Slot) (x : Nat) :
    let row := s.locate slot base
    (0 < row.len ∧ row.pos+row.len ≤ b.size ∧ x < 256^row.len) →
    f.put b s base slot x = .ok (paint f b row.pos row.len x row.len) := by
  intro row ⟨nz,bound,fit⟩
  have within : row.within b.size = true := by simpa [Span.within] using bound
  unfold Format.put
  simp only [← show row = s.locate slot base from rfl,decide_eq_true nz,within,decide_eq_true fit,
    Bool.and_self,ite_true,pure_bind,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp [paint,digitByte,Std.Legacy.Range.size,List.range_eq_range']
  rfl

private theorem paint_size : (paint f b p w x n).size = b.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paint_succ,set_size,ih]

private theorem set_read (b : ByteArray) (i j : Nat) (x : UInt8) (bound : i < b.size) :
    (b.set! i x)[j]? = if i = j then some x else b[j]? := by
  cases b with
  | mk data =>
    change (data.set! i x)[j]? = if i = j then some x else data[j]?
    simp [Array.getElem?_setIfInBounds,show i < data.size from bound]

private theorem digit_lt (f : Format) (h : k < w) : f.digit w k < w := by
  unfold Format.digit; split <;> omega

private theorem paint_outside (f : Format) (b : ByteArray) (p w x n j : Nat)
    (bound : p+w ≤ b.size) (hn : n ≤ w) (outside : j < p ∨ p+w ≤ j) :
    (paint f b p w x n)[j]? = b[j]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lim := digit_lt f (show n < w by omega)
    rw [paint_succ,set_read _ _ _ _ (by rw [paint_size]; omega),if_neg (by omega),ih (by omega)]

/-- Base-256 most-significant-first accumulation is the quotient by the as-yet
    unread low-order bytes. No class width enumeration. -/
def Fits (s : Schema) (base size : Nat) (slot : Slot) (x : Nat) : Prop :=
  let row := s.locate slot base
  0 < row.len ∧ row.pos+row.len ≤ size ∧ x < 256^row.len

theorem scalarFrame (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (slot : Slot) (x : Nat)
    (fit : Fits s base b.size slot x) :
    ∃ out, f.put b s base slot x=.ok out ∧ out.size=b.size ∧
      ∀ j, j < (s.locate slot base).pos ∨ (s.locate slot base).pos+(s.locate slot base).len ≤ j →
        out[j]?=b[j]? := by
  let w := s.locate slot base
  exact ⟨_,put_digit f b s base slot x fit,paint_size,
    fun j hout => paint_outside f b w.pos w.len x w.len j fit.2.1 (Nat.le_refl _) hout⟩
/-- Re-emitting a word whose original bytes already encode the value is the identity. -/
theorem putUnchanged (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (slot : Slot) (x : Nat)
    (fit : Fits s base b.size slot x)
    (same : ∀ i < (s.locate slot base).len,
      b[(s.locate slot base).pos+f.digit (s.locate slot base).len i]? = some ((x >>> (8*i)).toUInt8)) :
    f.put b s base slot x=.ok b := by
  let w := s.locate slot base
  have idn (n : Nat) (le : n≤w.len) : paint f b w.pos w.len x n=b := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [paint_succ,ih (by omega)]
      have si := same i (show i < w.len by omega)
      change b[w.pos+f.digit w.len i]? = some (digitByte x i) at si
      have pos := digit_lt f (show i < w.len by omega)
      have inside : w.pos + f.digit w.len i < b.size := by have h := fit.2.1; change w.pos+w.len ≤ b.size at h; omega
      rw [getElem?_pos b _ inside] at si
      rw [← Option.some.inj si]
      cases b with
      | mk ar =>
        apply ByteArray.ext
        simp [ByteArray.set!,Array.set!,Array.setIfInBounds,show w.pos+f.digit w.len i < ar.size from inside]
        exact Array.set_getElem_self inside
  exact (put_digit f b s base slot x fit).trans (congrArg Except.ok (idn w.len (Nat.le_refl _)))
end Patchelf.Research.ClassWrites
