import LayoutWindow
import StageWindow
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded Encoder
namespace ImageEncoding

/-- Interpret the encoder's own assignment fold in the same finite-window algebra used by the readers. -/
def assignments (e : ElfFile) : Words :=
  let size := encodedFileSize e
  (LayoutOS.writes e).filterMap fun (off,b) =>
    if off+b.size ≤ size then some (⟨off,b.size⟩,b) else none

theorem render (e : ElfFile) : encodeBody e = emit (zeroBytes (encodedFileSize e)) (assignments e) := by
  let n := encodedFileSize e
  let w (ws : Words) (i : Nat) (b : ByteArray) : Words := if i+b.size ≤ n then (⟨i,b.size⟩,b)::ws else ws
  let φ := fun ws => emit (zeroBytes n) ws
  have commute (ws i b) : φ (w ws i b) = splice (φ ws) i b := by
    have size : (φ ws).size=n := by simp [φ]
    simp only [φ,w,splice,size]
    split
    · next h =>
      change oneCopy (emit (zeroBytes n) ws) i b=_
      unfold oneCopy
      rw [size,Nat.min_eq_left (by omega)]
    · rfl
  have hom {α β : Type} (e : ElfFile) (ψ : α → β) (f : α → Nat → ByteArray → α) (g : β → Nat → ByteArray → β) (a : α)
      (step : ∀ a i b, ψ (f a i b) = g (ψ a) i b) :
      ψ (encodingWrites e f a) = encodingWrites e g (ψ a) := by
    unfold encodingWrites
    rw [←Array.foldl_hom ψ (g₁:=sectionWrite f) (g₂:=sectionWrite g)]
    · simp only [headerWrites,step]
    · intro x s
      unfold sectionWrite
      split <;> simp only [step]
  let select := fun (xs : LayoutOS.Writes) => xs.filterMap (fun (off,b) =>
    if off+b.size ≤ n then some (Span.mk off b.size,b) else none)
  have step (xs : LayoutOS.Writes) (i : Nat) (b : ByteArray) :
      select ((i,b)::xs) = w (select xs) i b := by by_cases h : i+b.size ≤ n <;> simp [select,w,h]
  have ws := hom e select (fun xs off b => (off,b)::xs) w [] step
  change encodeBody e = φ (select (LayoutOS.writes e))
  rw [show select (LayoutOS.writes e) = encodingWrites e w [] from ws]
  unfold encodeBody
  exact (hom e φ w splice [] commute).symm
end ImageEncoding
